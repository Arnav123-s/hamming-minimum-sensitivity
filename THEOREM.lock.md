# Theorem lock · Minimum sensitivity on Hamming graphs

Frozen 26 December 2026, before the mathematical Lean development. This is one two-sided extremal theorem. All three declarations below are required.

## Domain and normalization

For integers q ≥ 2 and n ≥ 0 take all words Fin n → Fin q. For a total map f into an arbitrary type of colors with decidable equality, replace x_i by a symbol a to obtain x[i ← a]. Write D_f(x) for the number of pairs (i,a) with f(x[i ← a]) ≠ f(x). The old symbol contributes nothing. Different replacement symbols are different neighbors. This counts vertices, even if several acquire the same color. Let s(f) be the maximum of D_f over all words. Every coordinate must be essential, meaning that for every i there exist x and a with f(x[i ← a]) ≠ f(x). No assumption of perfection, monotonicity, balance or binary output applies to the universal inequality.

## Exact conclusions in natural numbers

1. **Hamming.universal.** For every q ≥ 2, every n ≥ 0, every color type and every such essential f,
   n^(q−1) ≤ q^(2 s(f) + (q−2)).
2. **Hamming.lift.** For every q ≥ 2, k ≥ 0 and 1 ≤ m ≤ q^(4k), at dimension n = 4(k+1)+m there exists a surjective essential Boolean-valued f with
   s(f) ≤ (q−1)(2k+3).
   Use four cyclic checksums and an address selecting data on their joint zero set. An existence proof only for powers of two, prime powers, a fixed number of slots or an infinite subsequence does not suffice.
3. **Hamming.attainable.** For every q ≥ 2 and every n ≥ 1 there exists a surjective essential Boolean-valued f with
   q^(2 s(f)) ≤ (n q^10)^(q−1).

For n ≥ 1, applying increasing logarithms gives the interval
((q−1) log_q n − (q−2))/2 ≤ s_q(n) ≤ ((q−1)/2)(log_q n + 10)
for the minimum over colorings. This interpretation of the integer statements is elementary and is not a separate formal real-analysis claim. No optimality of additive constants is asserted.

## Correspondence

[Krotov, arXiv:2412.04461v2, 12 November 2026](https://arxiv.org/pdf/2412.04461v2), pp. 1–2 and §3, Theorem 3, pp. 12–14. The graph is H(n,q), not a graph on a subset of its vertices. Krotov requires a surjection onto a finite color set. The universal statement includes that model. Restricting arbitrary outputs to the finite image changes no neighbor comparison. Both existential statements use exactly two colors. The theorem sharpens the order of the remainder in Theorem 3. It does not address the perfect-coloring parameters of §2. At q=2 the universal bound overlaps the known sensitivity-weighted relevance bound. The matching construction is a distinct result. See also [Wegener, Thm 2](https://doi.org/10.1016/S0019-9958(85)80036-X), [Wellens, §5](https://arxiv.org/pdf/2005.00566v2#page=17), and [the binary proof](https://github.com/Arnav123-s/wellens-sensitivity/tree/v1.0.0).

## Rejection criteria

Reject missing essentiality, a partial-domain model, a count of changing coordinates in place of changing neighbors, a quotient by color, restrictions to special q, altered constants, failed source comparisons, a weakened existential or omission of any arity. Initial tests must include a genuine interaction of distinct directions, multiplicity within a direction, an essential Boolean example and countermodels for dropping essentiality, totality or the lower limits on q and n. No proof for the old binary upper bound alone constitutes completion. Historical priority is unconfirmed.
