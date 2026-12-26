# Verification and reproduction

## Scope

The three Lean targets are `Hamming.universal`, `Hamming.lift`, and `Hamming.attainable`. The [locked statements](THEOREM.lock.md) and [proof map](PROOF_MAP.md) give the quantifiers, units and limits. The paper derives the logarithmic form and binary growth rate from the integer inequalities. The Lean development neither asserts a priority claim nor formalizes the bibliographic interpretation.

**Historical priority remains unconfirmed pending independent specialist review.**

## Inputs

The complete replay below uses 64-bit Windows, PowerShell 7, Git, Python 3.13.15, mpmath 1.3.0 and pypdf 7.4.2. Use a short working path with several gigabytes free. Start in a new folder with both ZIP files and a copy of the [checksum list](SHA256SUMS). Obtain the following public tools and extract them beside the archives.

| Tool | Pinned input or SHA-256 |
|---|---|
| [Lean 4.19.0 Windows x64](https://github.com/leanprover/lean4/releases/tag/v4.19.0) | `lean-4.19.0-windows.zip` · `2c197a74b6d9c4d46363e34e06591165ed848237ba66de849f8b8d5539eb3895` |
| Lean compiler | `f59b0c515f65dbf96526279d77fb43152f76bdd77f5fb94f387b75139fafe68c` |
| Lake | `864d733fc2903cacaac67a5f705fa8dce917629c98c3a185d314e2f9860e7367` |
| Mathlib | [c44e0c8ee63ca166450922a373c7409c5d26b00b](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and the eight other revisions in [the manifest](lean/lake-manifest.json) |
| [Rust Nanoda](https://github.com/leanprover/lean4/releases/tag/v4.35.0) | Only `bin/nanoda_bin.exe` from the Windows x64 distribution, SHA-256 `de57d9dd7f647eb57398bc3dab4dcaa1d64f961f3f49964d5455fbddc73b35a8`. All Lean compilation and export use 4.19.0. |
| [Tectonic 0.17.0 Windows x64](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) | ZIP `f61ce51f0b0ade1015b7de7ef368541c5424e9756ecbd0d7af97d6d48030845f`, executable `99ffcfdbf1ebf8bdda9e791942e3d06aedb12463fddc33f07de6f5211c8bf08d` |
| TeX bundle | v33 index `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` |

### 1. Check and extract

Save the Tectonic executable as `tex-engine/tectonic.exe`. Run the following in one PowerShell session. The three files common to the archives are byte-identical.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:PYTHONUTF8 = '1'
$lean = (Resolve-Path 'lean-4.19.0-windows/bin').Path
$checker = (Resolve-Path 'lean-4.35.0-windows/bin/nanoda_bin.exe').Path
$tex = (Resolve-Path 'tex-engine/tectonic.exe').Path
$expected = @{}
foreach ($line in Get-Content -LiteralPath SHA256SUMS) {
  $digest,$name = $line -split '  ',2
  $expected[$name] = $digest
}
foreach ($z in 'hamming-theorem.zip','hamming-verification.zip') {
  if ((Get-FileHash -Algorithm SHA256 -LiteralPath $z).Hash -ne $expected[$z]) {
    throw "Archive checksum mismatch in $z"
  }
  python -I -B -m zipfile -e $z source
}
foreach ($k in $expected.Keys) {
  if ($k.EndsWith('.zip')) { continue }
  if ((Get-FileHash -Algorithm SHA256 -LiteralPath "source/$k").Hash -ne $expected[$k]) {
    throw "Source checksum mismatch in $k"
  }
}
python -m venv env
$py = (Resolve-Path 'env/Scripts/python.exe').Path
& $py -m pip install -r source/verification/requirements.txt
```

### 2. Prepare the external resources once

This is the network step. It builds a separate dependency tree and verifies the exact tagged ProofWidgets commit, three reference PDFs, and the cached TeX rendering. The arXiv versions and content digests are in [sources.py](verification/sources.py). No third-party article is redistributed.

```powershell
& $py -I -B -X utf8 -u source/verification/prepare.py --out inputs --lean-bin $lean --references --engine $tex
```

### 3. Replay from source without downloads

Keep the extracted folder unchanged. Run the following from its parent directory. A later run needs a new output folder. On a slow machine, compilation can take many minutes.

```powershell
& $py -I -B -X utf8 -u source/verification/verify.py --out replay --lean-bin $lean --checker $checker --deps inputs/project/.lake/packages --cache inputs/tex-cache --references inputs/references --engine $tex
foreach ($k in 'hamming-theorem.zip','hamming-verification.zip','SHA256SUMS') {
  if ((Get-FileHash -Algorithm SHA256 -LiteralPath $k).Hash -ne (Get-FileHash -Algorithm SHA256 -LiteralPath "replay/$k").Hash) {
    throw "Rebuild mismatch in $k"
  }
}
```

The compiler and checker logs are in `replay/kernel`. Look in `lake.log`, `Hamming.log`, `graph.log`, `match.log`, `match-lake.log` and `nanoda.log`. The six `reject-*` directories hold the deliberately corrupted streams and the reasons both checkers rejected them. An error in one of those negative controls is expected only if the driver confirms the specific failure. A nonzero driver exit is a failed verification.

If preparation fails at a download, inspect the named resource log and retry in a fresh input directory. If a PDF changed upstream, obtain the exact pinned revision. Do not change the accepted hashes to match a different source. For build errors, compare the tool hashes first, then inspect the first failing module. A proof tree previously built in place contains extra artifacts. Unpack the two archives in an empty directory before replaying.

## What is checked

- **Lean.** The entire proof project has 29 modules and three configuration files. The direct build uses a new object directory. Lake separately builds the same pinned project offline. A source filter checks every project file and import. A separate identity check binds all 32 files, including the finite enumeration and maximum helpers. It changes one input at a time and requires all 32 changes to be rejected. A rejection at this stage reports a difference in the source bytes, even for whitespace. The environment traversal starts at every project declaration and follows types, values, constructors, projections and recursor rules into the libraries. Its scope is the proof dependency closure. Unused compiler and library declarations are outside that scope. No unsafe or partial declarations, implementation substitutions, unapproved axioms or compiler trust primitives are accepted in that closure. The attribute control adds a reference to `Nat.repr` and requires a rejection. The verification utilities are outside the proof library.
- **Axioms and statements.** The 24 axiom reports cover the three claims and 21 model and witness checks. The allowlist is `propext`, `Classical.choice`, `Quot.sound`. Three explicit type assignments must succeed, then fail with a wrong donor.
- **Independent computations.** The [Python suite](verification/evidence.py) enumerates 158,114 labeled maps in ten finite tests. These include every two-valued table through four binary variables, three-valued tables on three binary variables, and all ternary two-position maps into three colors. It computes the graph by pairwise distance and checks the mask assignment for 156,808 essential positive-dimensional tables. It tests the construction on 202,486 words in 35 parameter settings and exercises 2,547 address choices across eight designs. Integer and rational inequalities decide the finite counts. Logarithm checks use 110 decimal digits. These finite tests do not replace the general proofs.
- **External kernel.** Nanoda checks the exported declarations with the same three allowed axioms. A separate reader rebuilds the stream expressions and compares them with both compiled environments using Lean's expression equivalence after removing elaborator metadata and normalizing the nonlogical let flag. The comparison covers the logical terms, up to binder naming and binder annotations. A different proof body and a different type are substituted separately at each headline. Only a single reference is changed each time. The donor is `Hamming.Checks.diagonal_onto`. The tests check detection of a specific type mismatch. They do not claim that a kernel should reject every alternative proof of a true statement. Both Nanoda and the independent reader must reject each substitution for the intended reason. A separate test alters each of the six reported totals and alters two module counts while preserving their sum. Nine further checks change the checker output or exit status. These controls target evidence reporting and are separate from the six changes to proofs and types.
- **Correspondence.** The mathematical reading was checked against [Krotov, version 2, pages 1, 2 and 12](https://arxiv.org/pdf/2412.04461v2#page=12), including the quantifier over all colorings. [The comparison code](verification/fidelity.py) pins the interpretations, equations, table, claim text, bibliography, source declarations and map. It checks for drift and includes deliberate corruptions. It does not prove the meaning of natural language. The article page for [Wellens](https://discreteanalysisjournal.com/article/57741-relationships-between-the-number-of-inputs-and-other-complexity-measures-of-boolean-functions) and the arXiv copy carry different article numbers. The citation uses the DOI and section. Wegener's name follows the printed article and Krotov's bibliography.
- **Reproduction.** Both public TeX builds use the same pinned inputs and timestamp. The two ZIP files have fixed names, order, timestamps and modes. The separate release audit also compares a complete extraction, exercises archive corruptions, checks the publication tree and commit, scans private and public documents separately including decoded PDF streams, and checks for active cloud sessions. The local audit also cross-checks the replay transcript and the raw logs. It tests eight incomplete summaries, eight corrupted log files and six false substitution records. The account, release and private-document checks remain local. Public replay ends at the line beginning with `PUBLIC`.

## Release audit output

Verbatim standard output from the local six-gate release check.

```text
G1 kernel=4.19.0 lake=offline direct=29 files=32 roots=338 closure=2006 helpers=0 forbidden=0 source_rejections=12 attribute_rejections=1 file_rejections=32
G2 headlines=3 witnesses=21 reports=24 extra_axioms=0 wrong_assignments_rejected=3
G3 dps=110 addresses=2547 binary_budgets=156 colorings=158114 control_pairs=21396 decay_rows=4750 dimensions=15750 essential=156810 gate_cases=32 injection_tables=156808 input_rejections=12 root_edges=1498100 sites=10 slot_rows=299535 tickets=4906668 words=202486 worked_masks=4 worked_words=3
MATCH 2006 types 1734 bodies 101 rules 338 roots 0 helpers 138962 expressions
Checked 2006 declarations with no errors
G4 lake_match=1 direct_match=1 names=c2b164f3c42373065a33c66abc8c9a3179e31d65b17b9416f57b002c350695a2 wrong_bodies=3 wrong_types=3 independent_rejections=6 coverage_rejections=7 diagnostic_rejections=9
G5 pdf_sources=3 primary_anchors=28 references=6 equations=17 map_rows=26 source_sites=96 fidelity_rejections=28 pdf_rejections=3
PUBLIC pdf=4fcf384240c60042702484594283c1bdaacaa1e55277500e9fde3afaf7be1b75 builds=2 warnings=0 box_diagnostics=0 rebuilt_archives=2
[colab] No active sessions found on server.
G6 public_files=68 extracted=65 archives=2 archive_rejections=6 private_files=5 map_links=120 pdf_streams=148 privacy_canaries=20 leaks=0 commits=1 blobs=68 receipt_rejections=22 sessions=0
AUDIT PASS gates=6
```
