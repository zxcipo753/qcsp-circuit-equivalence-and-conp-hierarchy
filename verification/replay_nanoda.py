#!/usr/bin/env python3
"""Authenticate and replay the exported Lean environment with nanoda."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE_SHA256 = "9d13a4da1cad75e1bffdb46b150c93959060e0ad36e94ce713ccc596219bab2d"
EXPORT_SHA256 = "f3dd69f8c3ffb5c1d2c47c9c28b40bc6ce1bd227c6d45eef053c5682f4c569b3"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"
# Fully qualified declaration names. Lean's export directives expose aliases in MainSpec.
ROOT_ORDER = """
QCSPCircuit.semilattice_greedy_iff
QCSPCircuit.semilattice_losing_certificate
QCSPCircuit.finite_prefix_collapse
QCSPCircuit.semilattice_prefix_collapse
QCSPCircuit.compileToTwoBlock_size
QCSPCircuit.flatMeet_and_p_hypotheses
QCSPCircuit.stableAt_hypotheses
QCSPCircuit.ArcConsistency.fixedPoint_stable
QCSPCircuit.ArcConsistency.fixedPoint_preserves_solutions
QCSPCircuit.ArcConsistency.arc_minima_solution
QCSPCircuit.ArcConsistency.decideCSP_iff
QCSPCircuit.ArcConsistency.pinned_arc_consistency_iff
QCSPCircuit.wildcard_preserves_flatMeet_and_p
QCSPCircuit.wildcard_identity_pair
QCSPCircuit.circuitsToQCSP_iff
QCSPCircuit.circuitsToQCSP_game_iff
QCSPCircuit.circuitsToQCSP_size
QCSPCircuit.qcspToCircuits_iff
QCSPCircuit.qcspToCircuits_row_iff
QCSPCircuit.qcspToCircuits_size
QCSPCircuit.abelian_single_identity_iff
QCSPCircuit.abelian_single_identity_size
QCSPCircuit.shared_abelian_single_iff
QCSPCircuit.shared_abelian_single_size
QCSPCircuit.wildcard_prefix_collapse
QCSPCircuit.prefixToCircuits_iff
QCSPCircuit.prefixToCircuits_size
QCSPCircuit.wildcard_losing_certificate
QCSPCircuit.six_element_bijection
QCSPCircuit.wildcard_axis_cardinality
QCSPCircuit.d232_twelve_elements
QCSPCircuit.axis_lower_reduction_iff
QCSPCircuit.axis_lower_reduction_size
QCSPCircuit.axis_sparse_witness_transfer
QCSPCircuit.zero_difference_counterexample
QCSPCircuit.mixed_axis_necessity_witness
QCSPCircuit.six_element_lower_iff
QCSPCircuit.layered_retraction_reduction
QCSPCircuit.layered_retraction_size
QCSPCircuit.log_power_gap
QCSPCircuit.canonical_form_exact
QCSPCircuit.canonical_form_size
QCSPCircuit.canonical_tree_exact
QCSPCircuit.expandCanonical_size
QCSPCircuit.ikk_fact_3_1
QCSPCircuit.sparseEquation_size
QCSPCircuit.sparse_axis_counterexample
QCSPCircuit.sparseRows_count
QCSPCircuit.sparseRows_complete
QCSPCircuit.evaluatePrefix_exact
QCSPCircuit.six_sparse_list
QCSPCircuit.six_sparse_search_iff
QCSPCircuit.six_sparse_search_count
QCSPCircuit.tau_pp_size_lower_bound
QCSPCircuit.layer_list_retraction_iff
QCSPCircuit.layer_list_retraction_size
QCSPCircuit.layer_game_reduction_iff
QCSPCircuit.layer_game_single_equation
QCSPCircuit.layer_game_equation_nodes
QCSPCircuit.layer_equation_game
QCSPCircuit.axis_cut_embed
QCSPCircuit.axis_retraction_reduction
QCSPCircuit.axis_retraction_size
QCSPCircuit.axis_game_retraction_iff
QCSPCircuit.Complexity.poly_turing_preserves_quasitime
QCSPCircuit.Complexity.adjacent_time_separation
QCSPCircuit.Complexity.many_one_is_turing
QCSPCircuit.Complexity.abstract_ascending_degrees
QCSPCircuit.Complexity.lower_log_power_littleO
QCSPCircuit.Complexity.ikk_lower_excludes_reduction
QCSPCircuit.Complexity.ikk_lower_excludes_polynomial_target
QCSPCircuit.Complexity.ikk_degree_separation
QCSPCircuit.Complexity.no_quasipolynomial_hardness
QCSPCircuit.Complexity.threeSAT_encoding_exact
QCSPCircuit.Complexity.sparseETH_excludes_cubic_time
QCSPCircuit.Complexity.complement_query
QCSPCircuit.Complexity.sparseETH_no_SAT_or_coSAT_reduction
QCSPCircuit.Encoding.decode_encode
QCSPCircuit.Encoding.encode_of_decode
QCSPCircuit.Encoding.encoded_language_exact
QCSPCircuit.Encoding.translate_language
QCSPCircuit.Encoding.six_word_reduction_exact
QCSPCircuit.Encoding.game_word_to_layer_equation
QCSPCircuit.Encoding.layer_equation_word_to_game
QCSPCircuit.Encoding.layer_word_reduction_exact
QCSPCircuit.Encoding.six_word_search_exact
QCSPCircuit.Encoding.sentence_input_bits
QCSPCircuit.Encoding.six_word_candidate_bound
QCSPCircuit.Encoding.word_losing_certificate
QCSPCircuit.Encoding.wildcard_coNP_of_verifier_time
QCSPCircuit.Encoding.query_many_one
QCSPCircuit.Encoding.all_words_candidate_bound
QCSPCircuit.Encoding.six_time_of_search_overhead
QCSPCircuit.Encoding.six_element_intermediate_of_cost_bounds
QCSPCircuit.Encoding.layer_degrees_of_cost_bounds
QCSPCircuit.PP.flatten_exact
QCSPCircuit.PP.flatten_size
QCSPCircuit.b4_preserves_s_g_f
QCSPCircuit.b4_full_prefix_collapse
QCSPCircuit.b4_coNAE3SAT_reduction
QCSPCircuit.b4_coNAE3SAT_size
QCSPCircuit.b4_single_hole_EGP
QCSPCircuit.b4_single_hole_size
QCSPCircuit.b4_generators_contain_binary_cube
QCSPCircuit.general_coCSP_embedding
QCSPCircuit.general_coCSP_size
QCSPCircuit.liftedTemplate_preserves
QCSPCircuit.liftedTemplate_full_prefix_collapse
QCSPCircuit.bq_full_prefix_collapse
QCSPCircuit.bq_preserves_flatMeet_and_s0
QCSPCircuit.bq_graph_exact_holes
QCSPCircuit.bq_graph_size
QCSPCircuit.column_normalization_iff
QCSPCircuit.core_column_normalization_iff
QCSPCircuit.bq_clique_min_support
QCSPCircuit.subalgebra_power_eq
QCSPCircuit.triangle_two_column_subalgebras
QCSPCircuit.slupecki_subset_surjection
QCSPCircuit.boolean_conservative_taylor_cases
QCSPCircuit.conservative_width1_collapsible
QCSPCircuit.conservative_fo_copying_reduction
QCSPCircuit.conservative_copy_size
QCSPCircuit.conservative_only_prime_two
""".split()
ROOTS = set(ROOT_ORDER)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inventory(path):
    names = {0: ""}
    declarations = set()
    theorems = set()
    axioms = set()
    with path.open("rb") as source:
        header = json.loads(next(source))["meta"]
        require(header["lean"]["version"] == "4.35.0", "unexpected Lean release")
        for line in source:
            row = json.loads(line)
            if "in" in row:
                part = row["str"] if "str" in row else row["num"]
                parent = names[part["pre"]]
                suffix = str(part["str"] if "str" in part else part["i"])
                names[row["in"]] = (parent + "." if parent else "") + suffix
            elif len(row) == 1:
                tag, value = next(iter(row.items()))
                entries = (value,)
                if tag == "inductive":
                    entries = value["types"] + value["ctors"] + value["recs"]
                for entry in entries:
                    name = names[entry["name"]]
                    require(name not in declarations, "duplicate declaration " + name)
                    declarations.add(name)
                    if tag == "thm":
                        theorems.add(name)
                    if tag == "axiom":
                        axioms.add(name)
    require(len(declarations) == 6462, "unexpected declaration count")
    require(len(ROOTS) == 123 and ROOTS <= theorems,
            "missing theorem roots: " + ", ".join(sorted(ROOTS - theorems)))
    require(axioms == AXIOMS, "unexpected axiom set: " + repr(axioms))


def check_sources(directory):
    spec = (directory / "MainSpec.lean").read_text(encoding="utf-8")
    exports = [ns + "." + name for ns, group in
               re.findall(r"^export\s+([\w.]+)\s*\(([^)]*)\)", spec, re.M)
               for name in group.split()]
    audit = (directory / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited = re.findall(r"^#print axioms MainSpec\.(\w+)\s*$", audit, re.M)
    require(len(exports) == 123 and set(exports) == ROOTS, "export list differs")
    require(len(audited) == 123 and set(audited) == {n.rsplit(".", 1)[1] for n in ROOTS},
            "axiom audit differs")


def replay(archive, bin_dir):
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == ARCHIVE_SHA256,
            "compressed SHA-256 mismatch")
    source_dir = HERE.parent / "lean"
    if source_dir.is_dir():
        check_sources(source_dir)
    with tempfile.TemporaryDirectory(prefix="qcsp-replay-") as temp:
        plain = Path(temp) / "export.ndjson"
        digest = hashlib.sha256()
        with gzip.open(archive, "rb") as packed, plain.open("wb") as out:
            for chunk in iter(lambda: packed.read(1 << 20), b""):
                digest.update(chunk)
                out.write(chunk)
        require(digest.hexdigest() == EXPORT_SHA256, "expanded SHA-256 mismatch")
        inventory(plain)
        cfg = Path(temp) / "nanoda.json"
        cfg.write_text(json.dumps({
            "export_file_path": str(plain), "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True, "nat_extension": True,
            "string_extension": True, "pp_to_stdout": True, "num_threads": 2, "print_success_message": True
        }), encoding="utf-8")
        run = subprocess.run([str(bin_dir.expanduser().resolve() / "nanoda_bin"), str(cfg)],
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(run.returncode == 0, "nanoda failed:\n" + run.stdout)
        require(re.search(r"\bChecked 6462 declarations with no errors\b", run.stdout),
                "nanoda did not confirm the expected declaration count:\n" + run.stdout)
    print("Both SHA-256 digests match. Verified 123 theorem roots and three axioms.")
    print("nanoda checked 6462 declarations with no errors.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "qcsp_lean_export.ndjson.gz")
    parser.add_argument("--bin-dir", type=Path, default=TOOLCHAIN)
    parser.add_argument("--list-roots", action="store_true", help="print the leanexport root arguments in order")
    args = parser.parse_args()
    if args.list_roots:
        print("\n".join(ROOT_ORDER))
        parser.exit()
    try:
        replay(args.certificate, args.bin_dir)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, "Replay failed: " + str(error) + "\n")
