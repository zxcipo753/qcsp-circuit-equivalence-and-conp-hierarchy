import QCSPCircuit

/-!
# Quantified constraints and circuit equivalence

All finite game, algebra, compiler, cardinality and modular simulation results
below are unconditional. In the canonical bank a stored residue is a coefficient
or a constant. Modular-gate coefficients encode repeated input wires. For fixed
primes this is linearly equivalent to expanding the wire multiplicities.

The hypothesis `SESH_SparseWitness hp power c` concerns equations between the
outputs of shared layered circuits on m inputs. Each satisfiable equation on
a circuit with g gates has a solution with at most c·log₂(2+m+g)^power
nonzero entries. The six-element search and the exact pp-presentation bound
use this hypothesis with power two. The quantitative form of the latter is
2^r ≤ |φ| whenever c(r+4)^2 < m. The modular circuit lower bound conjectured
by IKK and its implication to sparse solutions are external to those proofs.
The unconditional sparse transfer requires a nonzero target difference.

IKK Theorem 1.1 is a circuit-equivalence lower bound conditional on ETH.
The SAT non-hardness argument uses ETH for sparse 3-SAT itself. The formal
statement uses signed, unary-indexed clauses and an exponential lower bound
in the variable count at fixed clause density. Both SAT and its complement
are excluded as oracle sources for any cubic-log-time target. The separate
single-algebra absorbing-circuit conjecture with an unspecified exponent
supplies an unspecified quasipolynomial exponent. The oracle time theorems
use deterministic finite bit-stack programs.
The binary sentence and shared-circuit encoders have verified parsers. The
upward layer transformation and the six-element reduction preserve the
encoded languages even on malformed strings. The six-element bound counts
search rows as a function of the binary input length. Specializing the degree
theorem to the ordinary IKK hypotheses alone requires machine time bounds.
The two cost-conditional results use explicit polynomial query implementations
of the named word maps, polynomial time for the losing-certificate verifier,
and, for the six-element search, polynomial overhead per enumerated row.
The implementations meeting those bounds and the finitary-FPR evaluation
theorem remain open in this formalization.
-/

namespace MainSpec

export QCSPCircuit (
  semilattice_greedy_iff
  semilattice_losing_certificate
  finite_prefix_collapse
  semilattice_prefix_collapse
  compileToTwoBlock_size
  flatMeet_and_p_hypotheses
  stableAt_hypotheses
)

export QCSPCircuit.ArcConsistency (
  fixedPoint_stable
  fixedPoint_preserves_solutions
  arc_minima_solution
  decideCSP_iff
  pinned_arc_consistency_iff
)

export QCSPCircuit (
  wildcard_preserves_flatMeet_and_p
  wildcard_identity_pair
  circuitsToQCSP_iff
  circuitsToQCSP_game_iff
  circuitsToQCSP_size
  qcspToCircuits_iff
  qcspToCircuits_row_iff
  qcspToCircuits_size
  abelian_single_identity_iff
  abelian_single_identity_size
  shared_abelian_single_iff
  shared_abelian_single_size
)

export QCSPCircuit (
  wildcard_prefix_collapse
  prefixToCircuits_iff
  prefixToCircuits_size
  wildcard_losing_certificate
)

export QCSPCircuit (
  six_element_bijection
  wildcard_axis_cardinality
  d232_twelve_elements
  axis_lower_reduction_iff
  axis_lower_reduction_size
  axis_sparse_witness_transfer
  zero_difference_counterexample
  mixed_axis_necessity_witness
  six_element_lower_iff
  layered_retraction_reduction
  layered_retraction_size
  log_power_gap
)

export QCSPCircuit (
  canonical_form_exact
  canonical_form_size
  canonical_tree_exact
  expandCanonical_size
  ikk_fact_3_1
)

export QCSPCircuit (
  sparseEquation_size
  sparse_axis_counterexample
  sparseRows_count
  sparseRows_complete
  evaluatePrefix_exact
  six_sparse_list
  six_sparse_search_iff
  six_sparse_search_count
  tau_pp_size_lower_bound
)

export QCSPCircuit (
  layer_list_retraction_iff
  layer_list_retraction_size
  layer_game_reduction_iff
  layer_game_single_equation
  layer_game_equation_nodes
  layer_equation_game
)

export QCSPCircuit (
  axis_cut_embed
  axis_retraction_reduction
  axis_retraction_size
  axis_game_retraction_iff
)

export QCSPCircuit.Complexity (
  poly_turing_preserves_quasitime
  adjacent_time_separation
  many_one_is_turing
  abstract_ascending_degrees
  lower_log_power_littleO
  ikk_lower_excludes_reduction
  ikk_lower_excludes_polynomial_target
  ikk_degree_separation
  no_quasipolynomial_hardness
  threeSAT_encoding_exact
  sparseETH_excludes_cubic_time
  complement_query
  sparseETH_no_SAT_or_coSAT_reduction
)

export QCSPCircuit.Encoding (
  decode_encode
  encode_of_decode
  encoded_language_exact
  translate_language
  six_word_reduction_exact
  game_word_to_layer_equation
  layer_equation_word_to_game
  layer_word_reduction_exact
  six_word_search_exact
  sentence_input_bits
  six_word_candidate_bound
  word_losing_certificate
  wildcard_coNP_of_verifier_time
  query_many_one
  all_words_candidate_bound
  six_time_of_search_overhead
  six_element_intermediate_of_cost_bounds
  layer_degrees_of_cost_bounds
)

export QCSPCircuit.PP (
  flatten_exact
  flatten_size
)

export QCSPCircuit (
  b4_preserves_s_g_f
  b4_full_prefix_collapse
  b4_coNAE3SAT_reduction
  b4_coNAE3SAT_size
  b4_single_hole_EGP
  b4_single_hole_size
  b4_generators_contain_binary_cube
  general_coCSP_embedding
  general_coCSP_size
  liftedTemplate_preserves
  liftedTemplate_full_prefix_collapse
  bq_full_prefix_collapse
  bq_preserves_flatMeet_and_s0
  bq_graph_exact_holes
  bq_graph_size
  column_normalization_iff
  core_column_normalization_iff
  bq_clique_min_support
  subalgebra_power_eq
  triangle_two_column_subalgebras
)

export QCSPCircuit (
  slupecki_subset_surjection
  boolean_conservative_taylor_cases
  conservative_width1_collapsible
  conservative_fo_copying_reduction
  conservative_copy_size
  conservative_only_prime_two
)

end MainSpec
