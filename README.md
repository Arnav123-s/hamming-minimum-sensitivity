# Minimum sensitivity on Hamming graphs with all coordinates essential

**Arnav Sinha** · [Paper](Minimum-sensitivity.pdf) · [Proof map](PROOF_MAP.md) · [Verification record](VERIFIED.md)

A word has one neighbor for every way to change a single symbol. Count how many of those neighbors receive another color, and take the largest count over all words. How small can that maximum be if every coordinate matters somewhere?

For each fixed alphabet size $q \ge 2$, the minimum at length $n$ is

$$s_q(n)=\frac{q-1}{2}\log_q n+O_q(1).$$

The lower bound allows any number of colors. Two colors suffice for the matching upper bound in every positive dimension. In particular the largest possible number of essential binary inputs with sensitivity at most $s$ is of order $4^s$.

## What is proved

Theorem 1 of the paper has three integer statements. The [formal signatures](verification/Statements.lean) use the whole Hamming graph. The [model correspondence](lean/Hamming/Bridge.lean) identifies the counted replacements with distinct differently colored neighbors.

| Statement | Scope | Source |
|---|---|---|
| $n^{q-1}\le q^{2s(f)+q-2}$ | Every essential map, including dimension zero | [Hamming.universal](lean/Hamming/Universal.lean#L31) |
| $s(f)\le(q-1)(2k+3)$ | An essential Boolean surjection for $n=4(k+1)+m$, $k\ge0$, $1\le m\le q^{4k}$ | [Hamming.lift](lean/Hamming/Lift.lean#L24) |
| $q^{2s(f)}\le (nq^{10})^{q-1}$ | An essential Boolean surjection for every $n\ge1$ | [Hamming.attainable](lean/Hamming/Attainable.lean#L11) |

This sharpens the remainder in [Krotov, version 2, Theorem 3](https://arxiv.org/pdf/2412.04461v2#page=12). The [earlier binary proof](https://github.com/Arnav123-s/wellens-sensitivity/tree/v1.0.0) already gives the first inequality when $q=2$. The present construction gives the matching exponential order. The arguments impose no condition of monotonicity, balance or perfect coloring. The additive constants need not be optimal.

## Try the ternary example

From the extracted package, run the following with Python 3.13. The first number after the file name is the alphabet size. Each subsequent number is one symbol.

```console
python verification/construct.py 3 0 0 0 0 0 0 2 1 1 0
1
python verification/construct.py 3 1 0 0 0 0 0 2 1 1 0
0
```

All four row sums in the first word vanish modulo three, so the function reads the selected zero and returns one. In the second word the first flag changes. Its table entry is zero.

## Check the proof

1. Open the [paper](Minimum-sensitivity.pdf). The public and referee versions use identical equation numbers.
2. Use the [map](PROOF_MAP.md) to move from a claim to its definition or proof. The [statement record](THEOREM.lock.md) fixes all hypotheses and constants.
3. For a full replay, put [the theorem archive](hamming-theorem.zip) and [the verification archive](hamming-verification.zip) in a new directory. Follow [VERIFIED.md](VERIFIED.md). The archives share three identical files. [SHA256SUMS](SHA256SUMS) covers both archives and every loose file except itself.

For a shorter check, complete steps 1 and 2 of [the reproduction guide](VERIFIED.md) and run `lake build` inside `inputs/project` with Lean 4.19.0 on your path. Expect the three headline declarations and 21 witness checks to print their axioms. Step 3 adds the independent kernel and corruption tests, using the unchanged extraction.

The conclusions apply to the formal model described above. Historical priority is unconfirmed pending independent specialist review. OpenAI Codex assisted with the research, derivations, code, testing and writing, as detailed in the paper.

[Apache License 2.0](LICENSE) · [Notices](NOTICE)
