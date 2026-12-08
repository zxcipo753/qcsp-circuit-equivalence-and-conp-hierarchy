#!/usr/bin/env python3
"""Exact finite checks for the wildcard circuit and quantified game constructions."""

import argparse
import json
from pathlib import Path
from time import perf_counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def flat(x, y, star):
    return x if x == y else star


def stable(x, y, default, star):
    return x if x == y or y == default else star


def violation(relation, op, arity):
    """A counterexample to preservation, or None after exhausting all input rows."""
    for rows in product(sorted(relation), repeat=arity):
        out = tuple(map(op, *rows))
        if out not in relation:
            return rows, out
    return None


def gate(q, rule):
    """q ordinary colours, star=q. Only a star in an INPUT frees the output."""
    domain = range(q + 1)
    return {(x, y, z) for x, y, z in product(domain, repeat=3)
            if q in (x, y) or z == rule(x, y)}


def check_zm():
    domain = range(3)
    g_and = gate(2, min)
    g_or = gate(2, max)
    delta = {(0, 0), (1, 0), (2, 0), (1, 2), (2, 2)}
    # These binary relations exercise clause (6) without satisfying clause (5).
    f_examples = [{(0, 0), (0, 2)}, {(0, 1), (2, 2)}, {(0, 1), (0, 2)}]
    pins = [{(a,)} for a in domain]
    signatures = [[g_and, delta] + pins, [g_and, g_or] + pins, f_examples + pins]
    results = []
    for index, signature in enumerate(signatures):
        sg_pairs, f_pairs = [], []
        for a, c in permutations(domain, 2):
            def s(x, y):
                return stable(x, y, a, c)

            def g(x, y):
                return x if x == a or y != c else c

            def f(x, y, z):
                return x if x == y or y == z == a else c

            if all(violation(r, s, 2) is None and violation(r, g, 2) is None
                   for r in signature):
                sg_pairs.append((a, c))
            if all(violation(r, f, 3) is None for r in signature):
                f_pairs.append((a, c))
        assert all(violation(r, lambda x, y: flat(x, y, 2), 2) is None
                   for r in signature)
        if index == 0:
            assert sg_pairs == [(0, 2)] and not f_pairs
        elif index == 1:
            assert not sg_pairs and not f_pairs
        else:
            assert not sg_pairs and (0, 2) in f_pairs
        results.append({"joint_binary_pairs": sg_pairs, "ternary_pairs": f_pairs})
    witnesses = ((0, 1, 1), (2, 0, 2))
    image = tuple(x if x == 0 or y != 2 else 2 for x, y in zip(*witnesses))
    assert all(row in g_or for row in witnesses)
    assert image == (0, 1, 2) and image not in g_or
    return results


class GateTables:
    """Compose the pp-gate relations, retaining every admissible wire value."""

    def __init__(self, q):
        self.q = q
        domain = range(q + 1)
        rules = {
            "and": lambda x, y: int(x != 0 and y != 0),
            "or": lambda x, y: int(x != 0 or y != 0),
            "same_pos": lambda x, y: int(x == y and x != 0),
        }
        self.relations = {name: gate(q, rule) for name, rule in rules.items()}
        self.outputs = {
            name: {(x, y): frozenset(z for z in domain if (x, y, z) in r)
                   for x, y in product(domain, repeat=2)}
            for name, r in self.relations.items()
        }

    @lru_cache(maxsize=None)
    def combine(self, name, left, right):
        table = self.outputs[name]
        return frozenset(z for x in left for y in right for z in table[x, y])

    def fold(self, name, sets):
        result = sets[0]
        for next_set in sets[1:]:
            result = self.combine(name, result, next_set)
        return result

    @lru_cache(maxsize=None)
    def accepts_final(self, left, right):
        return any((x, y, x) in self.relations["and"] for x in left for y in right)

    def edge_formula(self, play, edges):
        if not edges:
            return False  # pp contradiction from two different pins
        touched, positive = [], []
        for i, j in edges:
            xy = play[i], play[j]
            touched.append(self.outputs["or"][xy])
            positive.append(self.outputs["same_pos"][xy])
        return self.accepts_final(self.fold("and", touched), self.fold("or", positive))

    def hypergraph_formula(self, play, edges):
        assert self.q == 2 and edges
        ones, zeros_or_ones = [], []
        for e in edges:
            wires = [frozenset([play[i]]) for i in e]
            ones.append(self.fold("and", wires))
            zeros_or_ones.append(self.fold("or", wires))
        return self.accepts_final(self.fold("and", zeros_or_ones), self.fold("or", ones))


def equality_mask(row):
    return sum(1 << bit for bit, (i, j) in enumerate(combinations(range(len(row)), 2))
               if row[i] == row[j])


def check_colouring():
    results = {}
    for q in range(2, 6):
        tables = GateTables(q)
        domain = range(q + 1)
        for r in tables.relations.values():
            assert violation(r, lambda x, y: stable(x, y, 0, q), 2) is None
            assert violation(r, lambda x, y: flat(x, y, q), 2) is None
        for x, y, z in product(domain, repeat=3):
            assert flat(x, q, q) == q
            assert flat(x, flat(y, z, q), q) == flat(flat(x, y, q), z, q)
            assert stable(x, stable(y, x, 0, q), 0, q) == flat(x, y, q)

        clique = list(combinations(range(q), 2))
        rows = list(product(domain, repeat=q))
        raw_holes = {r for r in rows if not tables.edge_formula(r, clique)}
        assert raw_holes == set(permutations(range(q)))
        # h(s)=t is possible iff equal coordinates of s are also equal in t.
        hole_masks = {equality_mask(t) for t in raw_holes}
        column_holes = {s for s in rows
                        if any(equality_mask(s) & ~m == 0 for m in hole_masks)}
        assert column_holes == set(permutations(domain, q))
        if q == 3:
            maps = list(product(domain, repeat=len(domain)))
            literal = {s for s in rows
                       if any(tuple(h[a] for a in s) in raw_holes for h in maps)}
            assert literal == column_holes
        assert (len(raw_holes), len(column_holes)) == (factorial(q), factorial(q + 1))
        results[q] = {"raw_holes": len(raw_holes), "column_holes": len(column_holes),
                      "least_support": min(len(set(row)) for row in column_holes)}

        edges4 = list(combinations(range(4), 2))
        masks = range(64) if q <= 3 else (0, 1, 13, 49, 63)
        for mask in masks:
            graph = [e for i, e in enumerate(edges4) if mask >> i & 1]
            for s in product(domain, repeat=4):
                expected = any(q in (s[i], s[j]) or s[i] == s[j] for i, j in graph)
                assert tables.edge_formula(s, graph) == expected
        # Repeated positions share the terminal value even when it is the star.
        assert all(tables.edge_formula((a,), [(0, 0)]) for a in domain)
        targets = list(product(range(q), repeat=2))
        for target in targets:
            edges = [(i, 2 + b) for i, a in enumerate(target) for b in range(q) if b != a]
            holes = {s for s in product(domain, repeat=2)
                     if not tables.edge_formula(s + tuple(range(q)), edges)}
            assert holes == {target}

    tables = GateTables(2)
    edges = list(combinations(range(4), 3))
    for mask in range(1, 1 << len(edges)):
        hypergraph = [e for i, e in enumerate(edges) if mask >> i & 1]
        pure_full = True
        for row in product(range(2), repeat=4):
            monochrome = any(len({row[i] for i in e}) == 1 for e in hypergraph)
            assert tables.hypergraph_formula(row, hypergraph) == monochrome
            pure_full &= monochrome
        assert pure_full == all(tables.hypergraph_formula(row, hypergraph)
                                for row in product(range(3), repeat=4))
    fano = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    assert all(tables.hypergraph_formula(row, fano) for row in product(range(3), repeat=7))
    assert all(any(len({row[i] for i in e}) == 1 for e in fano)
               for row in product(range(2), repeat=7))
    def tau(triples):
        return any(set(t) <= {0, 2} or set(t) <= {1, 2} for t in triples)

    mixed_triple = (0, 1, 2)
    assert tables.hypergraph_formula(mixed_triple, [(0, 1, 2)])
    assert not tau([mixed_triple])
    return results


def check_two_markers():
    """One strict marker overrides a wildcard. Check the literal ZM tests."""
    results = {}
    for q in (2, 3, 4):
        star, marker = q, q + 1
        domain = range(q + 2)
        accept = {0, star, marker}

        def lifted(arity, crisp):
            relation = set()
            table = {}
            for xs in product(domain, repeat=arity):
                if marker in xs:
                    values = {marker}
                elif star in xs:
                    values = set(domain)
                else:
                    values = {int(crisp(xs))}
                table[xs] = values
                relation.update(xs + (z,) for z in values)
            return relation, table

        agg, agg_table = lifted(2, lambda xy: all(x != 0 for x in xy))
        arity = 3 if q == 2 else 2
        test, test_table = lifted(arity, lambda xs: len(set(xs)) > 1)
        for r in (agg, test, {(a,) for a in accept}):
            assert violation(r, lambda x, y: stable(x, y, marker, star), 2) is None
            assert violation(r, lambda x, y: x if x == marker or y != star else star, 2) is None
            assert violation(r, lambda x, y, z: x if x == y or y == z == marker else star,
                             3) is None
        scopes = ([(0, 1, 2), (2, 1, 3)] if q == 2 else
                  list(combinations(range(4), 2)))
        for row in product(domain, repeat=4):
            local = [tuple(row[i] for i in scope) for scope in scopes]
            sets = [test_table[t] for t in local]
            outputs = sets[0]
            for choices in sets[1:]:
                outputs = set().union(*(agg_table[x, y] for x in outputs for y in choices))
            expected = any(star in t or marker in t or len(set(t)) == 1 for t in local)
            assert bool(outputs & accept) == expected
        for target in product(range(q), repeat=2):
            holes = set()
            for row in product(domain, repeat=2):
                leaves = []
                for i, colour in enumerate(target):
                    for b in range(q):
                        if b != colour:
                            args = (row[i], b, b) if arity == 3 else (row[i], b)
                            leaves.append(test_table[args])
                outputs = leaves[0]
                for choices in leaves[1:]:
                    outputs = set().union(*(agg_table[x, y] for x in outputs for y in choices))
                if not outputs & accept:
                    holes.add(row)
            assert holes == {target}
        results[q + 2] = {"test_rows": len(test), "aggregator_rows": len(agg)}
    return results


def check_solve_algorithms():
    """The published two-block row tests on small actual conjunctions."""
    n = 3
    domain = range(3)
    plays = set(product(domain, repeat=n))
    rows = set(product(domain, repeat=n + 1))  # one existential marker
    zero = (0,) * n
    units = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    base = gate(2, min)
    delta = {(0, 0), (1, 0), (2, 0), (1, 2), (2, 2)}
    family1 = [(base, t) for t in ((0, 1, 3), (1, 2, 3), (0, 0, 3), (3, 2, 0))]
    family1 += [(delta, t) for t in ((0, 3), (1, 3), (2, 3), (3, 2))]
    family2 = [(r, t) for r in ({(0, 1), (2, 2)}, {(0, 1), (0, 2)}, delta)
               for t in ((0, 3), (3, 1), (2, 3))]
    count = 0
    for method, stock in enumerate((family1, family2), 1):
        stock = stock + [({(a,)}, (3,)) for a in domain]
        for size in range(4):
            for atoms in combinations(stock, size):
                fibres = {u: set() for u in plays}
                for row in rows:
                    if all(tuple(row[i] for i in scope) in rel for rel, scope in atoms):
                        fibres[row[:n]].add(row[-1])
                asked = set(units) | {zero}
                background = 1 if method == 1 else 2
                singles = [tuple(0 if j == i else background for j in range(n)) for i in range(n)]
                asked.update(singles)
                if method == 1:
                    asked.add((1,) * n)
                    asked.add(tuple(int(fibres[u] != {1}) for u in singles))
                else:
                    marker = tuple(int(fibres[u] == {0}) for u in singles)
                    labels = units + [marker]
                    for _, scope in atoms:
                        for mask in range(1 << len(scope)):
                            included = [labels[j] for p, j in enumerate(scope) if mask >> p & 1]
                            asked.add(tuple(int(any(w[i] for w in included)) for i in range(n)))
                assert all(fibres[u] for u in asked) == all(fibres.values())
                count += 1
    return count


def direct_game(rows, prefix, domain, universal_choices=None):
    def play(history):
        if len(history) == len(prefix):
            return history in rows
        i = len(history)
        values = domain if universal_choices is None else universal_choices.get(i, domain)
        choices = (play(history + (a,)) for a in values)
        return (all if prefix[i] == "A" else any)(choices)
    return play(())


def cut_game(rows, prefix, domain, default=0):
    """Evaluate the two-block default-suffix formula on an explicit matrix relation."""
    universals = [i for i, tag in enumerate(prefix) if tag == "A"]
    cuts = [i for i, tag in enumerate(prefix)
            if tag == "E" and (i + 1 == len(prefix) or prefix[i + 1] == "A")]
    for u in product(domain, repeat=len(universals)):
        paths = [r for r in rows if tuple(r[i] for i in universals) == u]
        for cut in cuts:
            prefixes = {r[:cut + 1] for r in rows
                        if all(r[i] == default for i in universals if i > cut)}
            paths = [r for r in paths if r[:cut + 1] in prefixes]
        if not paths:
            return False
    return True


def greedy_game(rows, prefix, domain):
    star = len(domain) - 1

    def play(history):
        i = len(history)
        if i == len(prefix):
            return history in rows
        if prefix[i] == "A":
            return all(play(history + (a,)) for a in domain)
        feasible = {r[i] for r in rows if r[:i] == history and
                    all(r[j] == 0 for j in range(i + 1, len(prefix)) if prefix[j] == "A")}
        if not feasible:
            return False
        reply = next(iter(feasible)) if len(feasible) == 1 else star
        assert reply in feasible
        return play(history + (reply,))
    return play(())


def check_prefixes():
    total = 0
    for q in range(2, 6):
        domain = range(q + 1)
        tables = GateTables(q)
        sample = []
        if q == 2:
            cells = list(product(domain, repeat=2))
            for mask in range(1 << len(cells)):
                r = {v for i, v in enumerate(cells) if mask >> i & 1}
                if violation(r, lambda x, y: stable(x, y, 0, q), 2) is None:
                    sample.append((2, r))
        sample.extend((3, r) for r in tables.relations.values())
        a, o, e = (tables.relations[k] for k in ("and", "or", "same_pos"))
        for other in (a, o, e):
            for pin in (None, 0, 1, q):
                rows = {(x, y, z, t) for x, y, z, t in product(domain, repeat=4)
                        if (x, y, z) in a and (z, x, t) in other and
                        (pin is None or t == pin)}
                sample.append((4, rows))
        for arity, rows in sample:
            for prefix in product("AE", repeat=arity):
                truth = direct_game(rows, prefix, domain)
                assert cut_game(rows, prefix, domain) == truth
                assert all(cut_game(rows, prefix, domain, d) for d in domain) == truth
                assert greedy_game(rows, prefix, domain) == truth
                total += 1
    return total


def check_affine_fibres():
    carrier = list(product(range(2), range(3)))

    def w(x, y, z):
        return (x[0] ^ y[0] ^ z[0], flat(flat(x[1], y[1], 2), z[1], 2))

    relation = {(u, v) for u, v in product(carrier, repeat=2)
                if (u[1], v[1]) != (0, 0) or u[0] == v[0]}
    theta = {(u, v) for u, v in product(carrier, repeat=2) if u[0] == v[0]}
    add = {(x, y, z) for x, y, z in product(carrier, repeat=3) if x[0] ^ y[0] == z[0]}
    assert all(violation(r, w, 3) is None for r in (relation, theta, add))
    for x, y in product(carrier, repeat=2):
        p = w(x, x, y)
        assert w(x, x, x) == x and p == w(x, y, x) == w(y, x, x) == w(x, x, p)
    assert {(u[0], v[0]) for u, v in relation} == set(product(range(2), repeat=2))
    assert {(u[1], v[1]) for u, v in relation} == set(product(range(3), repeat=2))
    assert len(relation) == 34 and ((0, 0), (1, 0)) not in relation
    for b, d in product(range(2), repeat=2):
        fibre = {(x, y) for (l, x), (r, y) in relation if (l, r) == (b, d)}
        assert {x for x, _ in fibre} == {y for _, y in fibre} == set(range(3))
    return {"present": len(relation), "possible": len(carrier) ** 2}


def mixed_wnu(x, y, z):
    """Conservative minority on {0,1}; majority on every other pair."""
    if {x, y, z} <= {0, 1}:
        return x ^ y ^ z
    if y == z:
        return y
    return x


def check_conservative():
    cases = 0
    for d in range(3, 7):
        domain = range(d)
        for x, y, z in product(domain, repeat=3):
            assert mixed_wnu(x, y, z) in (x, y, z)
            assert mixed_wnu(x, x, x) == x
            assert mixed_wnu(x, x, y) == mixed_wnu(x, y, x) == mixed_wnu(y, x, x)
        affine = {r for r in product(range(2), repeat=3) if sum(r) % 2 == 0}
        assert violation(affine, mixed_wnu, 3) is None
        matrices = [affine,
                    {r for r in product(domain, repeat=3) if r[0] == r[2]},
                    {r for r in product(domain, repeat=3) if r[0] == r[1] and r[2] in (0, 1)}]
        for matrix in matrices:
            for prefix in product("AE", repeat=3):
                universals = [i for i, label in enumerate(prefix) if label == "A"]
                tests = [{i: (b,) for i in universals if i != free}
                         for free in [None] + universals for b in domain]
                assert direct_game(matrix, prefix, domain) == all(
                    direct_game(matrix, prefix, domain, choices) for choices in tests)
        for size in range(3, d + 1):
            for elements in combinations(domain, size):
                subset = set(elements)
                factors = [subset - {a} for a in elements]
                assert any({mixed_wnu(*xs) for xs in product(*parts)} == subset
                           for parts in product(factors, repeat=3))
                cases += 1
        for a, b in combinations(domain, 2):
            # Generate arbitrary binary-support words by adding one deviation.
            # On this pair the constant wire changes majority into join,
            # or changes minority into a bit addition based at a.
            pad = a if (a, b) == (0, 1) else b
            for target in product((a, b), repeat=4):
                current = (a,) * 4
                for i in range(4):
                    row = tuple(target[j] if i == j else a for j in range(4))
                    current = tuple(mixed_wnu(x, y, pad) for x, y in zip(current, row))
                assert current == target
    for p in (3, 5):
        assert (0 - 1 + 0) % p not in (0, 1)
    assert (0 ^ 1 ^ 2) not in (0, 1, 2)
    return cases


def compile_identities(universals, pins, constraints, star):
    """Compile a two-block wildcard-gate matrix into a shared DAG and equalities."""
    nodes, comparisons, forced = [], [], {}

    def node(kind, data):
        nodes.append((kind, data))
        return len(nodes) - 1

    def source(var, term):
        if var in forced:
            comparisons.append((forced[var], term))
        else:
            forced[var] = term

    for var in universals:
        source(var, node("input", var))
    for var, value in pins:
        if value != star:
            source(var, node("constant", value))
    changed = True
    while changed:
        changed = False
        for label, inputs, output in constraints:
            if output not in forced and all(v in forced for v in inputs):
                forced[output] = node(label, tuple(forced[v] for v in inputs))
                changed = True
    if any(value == star and var in forced for var, value in pins):
        return None
    for label, inputs, output in constraints:
        if all(v in forced for v in inputs):
            term = node(label, tuple(forced[v] for v in inputs))
            comparisons.append((term, forced[output]))
    return nodes, comparisons


def identities_hold(compiled, functions, assignment):
    if compiled is None:
        return False
    nodes, comparisons = compiled
    values = []
    for kind, data in nodes:
        if kind == "input":
            values.append(assignment[data])
        elif kind == "constant":
            values.append(data)
        else:
            values.append(functions[kind](*(values[j] for j in data)))
    return all(values[i] == values[j] for i, j in comparisons)


def axis_algebra():
    moduli = (2, 3, 2)
    zero = (0, 0, 0)
    large = list(product(*(range(p) for p in moduli)))
    axes = [zero, (1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1)]
    index = {v: i for i, v in enumerate(axes)}

    def on_axis(j, value):
        return tuple(value % p if j == i else 0 for i, p in enumerate(moduli))

    def split(x):
        return tuple(index[on_axis(j, value)] for j, value in enumerate(x))

    functions = {}
    for j in range(3):
        def project(x, j=j):
            return index[on_axis(j, axes[x][j])]

        def add(x, y, j=j):
            return index[on_axis(j, axes[x][j] + axes[y][j])]

        def negate(x, j=j):
            return index[on_axis(j, -axes[x][j])]

        functions[f"e{j}"] = project
        functions[f"plus{j}"] = add
        functions[f"neg{j}"] = negate
        if j < 2:
            def transfer(x, j=j):
                return index[on_axis(j, int(axes[x][j + 1] != 0))]

            functions[f"v{j}"] = transfer

    def decode(wires):
        return tuple(axes[v][j] for j, v in enumerate(wires))

    assert {decode(t) for t in product(range(5), repeat=3)} == set(large)
    for x, y in product(large, repeat=2):
        xx, yy = split(x), split(y)
        z = tuple((u + v) % p for u, v, p in zip(x, y, moduli))
        assert decode([functions[f"plus{j}"](xx[j], yy[j]) for j in range(3)]) == z
        assert decode([functions[f"neg{j}"](xx[j]) for j in range(3)]) == tuple(
            -u % p for u, p in zip(x, moduli))
        # v_0(e_1(x) + v_1(y)) + e_0(y) uses both transfers.
        middle = functions["plus1"](xx[1], functions["v1"](yy[2]))
        result = functions["plus0"](functions["v0"](middle), yy[0])
        assert axes[result] == on_axis(0, int((x[1] + int(y[2] != 0)) % 3 != 0) + y[0])
    for x in large:
        for j in range(3):
            original = split(x)
            wires = [0, 0, 0]
            wires[j] = functions[f"e{j}"](original[j])
            assert decode(wires) == on_axis(j, x[j])
            if j < 2:
                wires[j] = functions[f"v{j}"](original[j + 1])
                assert decode(wires) == on_axis(j, int(x[j + 1] != 0))
    axis_sets = [{index[on_axis(j, x[j])] for x in large} for j in range(3)]
    slices = {x for choices in product(axis_sets, repeat=3) for x in product(*choices)}
    assert slices == set(product(range(5), repeat=3))
    # This ordinary circuit identity holds on the axes and fails on the product.
    def mixed_value(x):
        v = int(x[2] != 0)
        return int((x[1] + v) % 3 != 0) ^ int(x[1] != 0) ^ v

    assert all(mixed_value(x) == 0 for x in axes)
    assert mixed_value((0, 1, 1)) == 1
    for i, x in enumerate(axes):
        high = functions["v1"](i)
        first = functions["v0"](functions["plus1"](i, high))
        correction = functions["plus0"](functions["v0"](i), functions["v0"](high))
        assert axes[functions["plus0"](first, correction)][0] == mixed_value(x)

    # Exhaust the two polymorphism tables for every basic six-point gate.
    for label, fun in functions.items():
        arity = 2 if label.startswith("plus") else 1
        r = {xs + (z,) for xs in product(range(6), repeat=arity) for z in range(6)
             if 5 in xs or z == fun(*xs)}
        assert violation(r, lambda x, y: flat(x, y, 5), 2) is None
        assert violation(r, lambda x, y: x if y != 5 else 5, 2) is None
    assert len(functions) == 11
    return functions


def check_circuit_translation():
    axis = axis_algebra()
    total = 0
    for q in range(2, 6):
        domain = range(q + 1)
        if q == 5:
            funcs = {"b": axis["plus1"], "t": axis["v0"], "id": lambda x: x}
        else:
            funcs = {"b": lambda x, y: (x + y) % q, "t": lambda x: -x % q, "id": lambda x: x}
        stock = [("b", (0, 1), 2), ("t", (2,), 0), ("b", (1, 1), 2),
                 ("t", (1,), 1), ("id", (2,), 1), ("id", (1,), 2)]
        triples = list(product(domain, repeat=3))
        for choice in range(1 << len(stock)):
            atoms = [a for j, a in enumerate(stock) if choice >> j & 1]
            base = [row for row in triples if all(
                any(row[i] == q for i in args) or
                row[out] == funcs[label](*(row[i] for i in args))
                for label, args, out in atoms)]
            for pins in ([], [(0, 1)], [(2, q)], [(1, 0), (1, 1)], [(1, q), (1, 0)]):
                rows = [r for r in base if all(r[i] == a for i, a in pins)]
                for universals in ((), (0,), (1, 2), (0, 1, 2)):
                    projected = {tuple(r[i] for i in universals) for r in rows}
                    tests = compile_identities(universals, pins, atoms, q)
                    full = True
                    for u in product(range(q), repeat=len(universals)):
                        ok = identities_hold(tests, funcs, dict(zip(universals, u)))
                        assert ok == (u in projected)
                        full &= ok
                    assert full == (len(projected) == (q + 1) ** len(universals))
                    total += 1
        graph = gate(q, funcs["b"])
        cycle = {r for r in triples if r in graph and (r[2], r[1], r[0]) in graph}
        for matrix in (graph, cycle):
            for prefix in product("AE", repeat=3):
                truth = direct_game(matrix, prefix, domain)
                assert cut_game(matrix, prefix, domain) == greedy_game(matrix, prefix, domain) == truth
        for a, b, c, d in product(range(q), repeat=4):
            first = [(a * x + b) % q for x in range(q)]
            second = [(c * x + d) % q for x in range(q)]
            aggregate = first[0] == second[0] == 0 and all(
                (x + y) % q == 0 for x, y in product(first, second))
            assert aggregate == (not any(first) and not any(second))
    return total


def primes(h):
    return tuple(2 + i % 2 for i in range(h))


def axis(h, i, value):
    return (0,) * i + (value,) + (0,) * (h - i - 1)


def carrier(moduli):
    return list(product(*(range(p) for p in moduli)))


def axis_values(moduli):
    h = len(moduli)
    return [(0,) * h] + [axis(h, j, a) for j, p in enumerate(moduli) for a in range(1, p)]


def layer_add(x, y, moduli):
    return tuple((a + b) % p for a, b, p in zip(x, y, moduli))


def layer_neg(x, moduli):
    return tuple(-a % p for a, p in zip(x, moduli))


def erase(x, j, moduli):
    return layer_add(x, layer_neg(axis(len(x), j, x[j]), moduli), moduli)


def check_retractions():
    counts = {}
    for h in (3, 5):
        small, big = primes(h), primes(h + 2)
        large = carrier(big)
        pad = lambda x: x + (0, 0)
        cut = lambda x: x[:h]
        assert {cut(x) for x in large} == set(carrier(small))
        for x in large:
            assert cut(pad(cut(x))) == cut(x)
            assert erase(erase(x, h, big), h + 1, big) == pad(cut(x))
            # Lift the old identity x = sum_j e_j(x) and compare masked outputs.
            total = (0,) * (h + 2)
            for j in range(h):
                total = layer_add(total, axis(h + 2, j, x[j]), big)
            assert erase(erase(x, h, big), h + 1, big) == total
            assert (x == total) == (not any(x[h:]))
            assert cut(layer_neg(x, big)) == layer_neg(cut(x), small)
            for j in range(h):
                assert cut(axis(h + 2, j, x[j])) == axis(h, j, cut(x)[j])
                if j + 1 < h:
                    assert cut(axis(h + 2, j, int(x[j + 1] != 0))) == axis(h, j, int(cut(x)[j + 1] != 0))
        for x, y in product(large, repeat=2):
            assert cut(layer_add(x, y, big)) == layer_add(cut(x), cut(y), small)

        small_axes, big_axes = axis_values(small), axis_values(big)
        assert len(small_axes) + 1 == 2 + (3 * h) // 2
        assert {cut(x) for x in big_axes} == set(small_axes)
        def mask(t, x):
            nonzero = next((j for j, a in enumerate(x) if a), None)
            return x if nonzero is None or nonzero < t else (0,) * len(x)

        for x in big_axes:
            assert mask(h, x) == pad(cut(x))
            for t in range(3, h, 2):
                assert cut(mask(t, x)) == mask(t, cut(x))
        for x, y in product(big_axes, repeat=2):
            for j, p in enumerate(small):
                result = axis(h + 2, j, (x[j] + y[j]) % p)
                assert cut(result) == axis(h, j, (cut(x)[j] + cut(y)[j]) % p)
        # Exhaust all comparisons among bare inputs, constants, old masks and gate results.
        def refs(x, y, dimension):
            result = [x, y, (0,) * dimension, axis(dimension, 0, 1)]
            result.extend(mask(t, y) for t in range(3, h, 2))
            for j, p in enumerate(small):
                result.extend((axis(dimension, j, x[j]), axis(dimension, j, -x[j] % p),
                               axis(dimension, j, (x[j] + y[j]) % p)))
                if j + 1 < h:
                    result.append(axis(dimension, j, int(y[j + 1] != 0)))
            return result

        for x, y in product(big_axes, repeat=2):
            old = refs(cut(x), cut(y), h)
            lifted = [mask(h, z) for z in refs(x, y, h + 2)]
            assert lifted == [pad(z) for z in old]
            for i, j in combinations(range(len(old)), 2):
                assert (old[i] == old[j]) == (lifted[i] == lifted[j])
        assert any(x != mask(h, x) for x in big_axes)
        counts[str(h) + " to " + str(h + 2)] = {
            "ambient_binary_rows": len(large) ** 2, "axis_binary_rows": len(big_axes) ** 2,
            "source_wildcard_axis_size": len(small_axes) + 1}
    return counts


def check_difference():
    moduli = primes(3)
    zero = (0, 0, 0)
    axes = axis_values(moduli)
    product_values = carrier(moduli)
    for j in range(3):
        projected = [axis(3, j, x[j]) for x in product_values]
        # The reflexive equation has an ambient zero solution at support zero.
        t = lambda x: axis(3, 0, int(x[1] != 0))
        difference = lambda x: layer_add(t(x), layer_neg(t(x), moduli), moduli)
        assert difference(axis(3, j, zero[j])) == zero
        assert all(difference(x) == zero for x in axes)
        for d in product_values:
            if d == zero:
                continue
            # Compare the projected identity x = t(x) against every nonzero target.
            for y, x in zip(product_values, projected):
                if layer_add(x, layer_neg(t(x), moduli), moduli) == d:
                    assert x in axes and x != t(x) and int(x != zero) <= int(y != zero)
    return {"axes": len(moduli), "targets": len(product_values), "reflexive_failures": 0}


def example_dag(h):
    # References 0 and 1 are inputs. Transfers propagate information down every layer.
    gates = [("const", tuple(1 for _ in range(h))), ("add", 0, 1), ("neg", 0),
             ("add", 3, 3), ("add", 2, 5), ("wire", 6)]
    for j in reversed(range(h - 1)):
        ref = len(gates) + 1
        gates.extend([("transfer", j, ref), ("proj", j, 4), ("add", ref + 1, ref + 2)])
    return gates


def direct_dag(moduli, gates, inputs):
    values = list(inputs)
    h = len(moduli)
    for kind, *arg in gates:
        if kind == "const":
            value = arg[0]
        elif kind == "wire":
            value = values[arg[0]]
        elif kind == "add":
            value = layer_add(values[arg[0]], values[arg[1]], moduli)
        elif kind == "neg":
            value = layer_neg(values[arg[0]], moduli)
        else:
            j, ref = arg
            a = values[ref][j] if kind == "proj" else int(values[ref][j + 1] != 0)
            value = axis(h, j, a)
        values.append(value)
    return values


def canonical_bank(moduli, gates, m):
    # Port -1 is the bias. The last r ports index nonzero tests one layer higher.
    bank = []
    for j, p in enumerate(moduli):
        forms = [{i: 1} for i in range(m)]
        for kind, *arg in gates:
            if kind == "const":
                form = {-1: arg[0][j]}
            elif kind == "wire":
                form = forms[arg[0]]
            elif kind == "add":
                left, right = (forms[i] for i in arg)
                form = {i: (left.get(i, 0) + right.get(i, 0)) % p for i in left.keys() | right.keys()}
            elif kind == "neg":
                form = {i: -v % p for i, v in forms[arg[0]].items()}
            elif kind == "proj":
                form = forms[arg[1]] if j == arg[0] else {}
            else:
                form = {m + arg[1]: 1} if j == arg[0] else {}
            forms.append(form)
        bank.append(forms)
    return bank


def affine_layer(forms, ports, modulus):
    signals = ports + [1]  # indexed by -1 for the bias
    return [sum(coef * signals[i] for i, coef in f.items()) % modulus for f in forms]


def check_canonical():
    counts = {}
    for h in (3, 5):
        moduli = primes(h)
        gates = example_dag(h)
        m, r = 2, 2 + len(gates)
        bank = canonical_bank(moduli, gates, m)
        zero = (0,) * h
        domain = carrier(moduli)
        tests = product(domain if h == 3 else axis_values(moduli), repeat=2)
        checked = 0
        for xs in tests:
            expected = direct_dag(moduli, gates, xs)
            upper = [0] * r
            for j in reversed(range(h)):
                ports = [x[j] for x in xs] + [int(v != 0) for v in upper]
                upper = affine_layer(bank[j], ports, moduli[j])
                assert upper == [v[j] for v in expected]
            checked += 1
        frozen = direct_dag(moduli, gates, [zero] * m)
        boolean_tests = 0
        for k in range(1, h):
            for bits in product((0, 1), repeat=m):
                expected = direct_dag(moduli, gates, [axis(h, k, b) for b in bits])
                outputs = [int(k + 1 < h and v[k + 1] != 0) for v in frozen]
                for layer in range(k, 0, -1):
                    primary = list(bits) if layer == k else [0] * m
                    outputs = [int(v != 0) for v in affine_layer(bank[layer], primary + outputs, moduli[layer])]
                    assert outputs == [int(v[layer] != 0) for v in expected]
                    boolean_tests += 1
        counts[h] = {"input_pairs": checked, "modular_output_vectors": boolean_tests, "references": r}
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write the deterministic check results")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    start = perf_counter()
    results = {name: check() for name, check in (
        ("three_point_operations", check_zm), ("two_block_algorithms", check_solve_algorithms),
        ("colouring", check_colouring), ("strict_gate_tables", check_two_markers),
        ("prefix_comparisons", check_prefixes), ("affine_fibres", check_affine_fibres),
        ("conservative_subset_surjections", check_conservative),
        ("wildcard_projection_comparisons", check_circuit_translation),
        ("retractions", check_retractions), ("difference_transfer", check_difference),
        ("canonical_form_and_modular_simulation", check_canonical))}
    results["status"] = "passed"
    if args.json:
        args.json.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("All finite checks passed in {:.3f} s.".format(perf_counter() - start))


if __name__ == "__main__":
    main()
