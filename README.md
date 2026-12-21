# Order-46 Descent and Sharpness Witness for the Five-Colour Triangle Threshold (Erdős Problem #1011)

**Version 0.2.0** (Lean and Mathlib `v4.37.0`, Lean's module system; the five headline theorems are stated in `Challenge.lean` and declared in `Solution.lean` for registry comparison). The general [Erdős Problem #1011](https://www.erdosproblems.com/1011) (determining $f_r(n)$ for all $r$ and $n$) and the five-colour orders $25 \le n \le 45$ remain **open**. This repository formalizes and kernel-verifies in Lean 4 the exact order-$46$ threshold for $r = 5$, clearly separating unconditional theorems from the single conditional order-$47$ input:

- **Unconditional Lean 4 theorems (`Five/Structure.lean`; declared with their public names in `Solution.lean`):**
  1. **Sharpness witness (`Five.Example.lower`):** an explicit $46$-vertex triangle-free simple graph `Five.Example.W` with chromatic number $\ge 5$ (`Five.Example.chrom`), triangle-freeness (`Five.Example.free`), and exactly $405$ edges (`Five.Example.count`), proving $406 \le m$ for every $m \in \mathrm{Erdos1011.thresholds}\;5\;46$.
  2. **Small-independence upper bound (`Five.smallSides`):** every triangle-free simple graph on `Fin 46` with chromatic number $\ge 5$ and independence number $\le 19$ has at most $405$ edges (via the general cross-edge pricing theorem `Five.surplus` and degree-sum bound `Five.square_bound`).
  3. **One-step descent (`Five.descend`):** `426 ∈ Erdos1011.thresholds 5 47 → 406 ∈ Erdos1011.thresholds 5 46`.
- **Conditional exact threshold at $n = 46$ (`Five.exact46`):**
  - Conditional on the explicit Lean hypothesis `prev : 426 ∈ Erdos1011.thresholds 5 47`, proves `IsLeast (Erdos1011.thresholds 5 46) 406`.
  - This hypothesis is **not** imported from any external repository. Externally, `426 ∈ Erdos1011.thresholds 5 47` is the $n = 47$ specialization of the five-colour theorem for $n \ge 47$ proved by Prabhav Agrawal (`Erdos1011.Five.exact_ge47` / `Erdos1011.Five.sharp_triangle_threshold` in [`prabhavag/erdos-1011-five-colour`](https://github.com/prabhavag/erdos-1011-five-colour/blob/6cb08e892d89f24cc06ef20e1d5664482f6b8277/Solution.lean), Palomar Registry [`PALOMAR-2026-11-28-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000008), recorded in `google-deepmind/formal-conjectures` PR #8463).

**Author:** Nicolas Fernando Martini ([`rolottr`](https://github.com/rolottr))  
**Upstream definition:** `Erdos1011.thresholds` copied byte-for-byte from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1011.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (source file SHA-256 `0bccc86aec1596385ff60a7140308ddd0f365b7e0725e478e4f7584e62297cb6`).  
**Prior work note:** Prior literature and Lean 4 formalizations determine $f_2(n)$, $f_3(n)$, $f_4(n)$ for all $n$, $f_5(n)$ for $n \le 24$, and $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6$ for $n \ge 47$ (see **Prior work** below, checked 20 December 2026). No earlier public proof or formalization of `IsLeast (Erdos1011.thresholds 5 46) 406` (or the descent `426 ∈ Erdos1011.thresholds 5 47 → IsLeast (Erdos1011.thresholds 5 46) 406`) was found on 20 December 2026 in the sources checked.

## The problem

[Erdős Problem #1011](https://www.erdosproblems.com/1011) (Erdős 1971) asks to determine $f_r(n)$, the least number of edges such that every simple graph on $n$ vertices with at least $f_r(n)$ edges and chromatic number at least $r$ contains a triangle.

In [`FormalConjectures/ErdosProblems/1011.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1011.lean) (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), the set of triangle-forcing thresholds is defined as:

```lean
namespace Erdos1011

open SimpleGraph

/-- Edge thresholds that force a triangle in every $n$-vertex graph of chromatic number at least
$r$. -/
def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}
```

`Five/Pin.lean` preserves this namespace, `open SimpleGraph` command, and `thresholds` definition byte-for-byte (narrowing imports to the two Mathlib simple-graph modules required and omitting the open conjecture declarations), and adds two local transfer lemmas (`Erdos1011.upper_transfer` and `Erdos1011.lower_transfer`). `Challenge.lean` repeats the definition word for word, so that it depends on Mathlib only.

## Main Lean 4 theorems

All 44 theorem declarations across `Five.Pin` and `Five.Structure` compile with Lean `v4.37.0` / Mathlib `v4.37.0`, pass kernel replay via `leanchecker`, and pass an out-of-band axiom audit (`tools/lean_gate.py` / `tools/lean/GateAudit.lean`) with zero `sorry`, zero `admit`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The five headline theorems keep the public names below and are declared in `Solution.lean` from their backing theorems `surplus_thm`, `smallSides_thm`, `descend_thm`, `lower_thm` and `exact46_thm` of `Five/Structure.lean`; the same statements are left as `sorry` in the Mathlib-only `Challenge.lean`, which is what a registry's Comparator checks `Solution.lean` against (`comparator.json` names the five). The same gate audits the five public theorems (49 declarations in total).

```lean
-- Unconditional small-independence upper bound at n = 46
theorem Five.smallSides {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) :
    G.edgeSet.ncard ≤ 405

-- Unconditional one-step descent from n = 47 to n = 46
theorem Five.descend (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46

-- Unconditional 405-edge triangle-free 5-chromatic witness on Fin 46
theorem Five.Example.chrom : 5 ≤ W.chromaticNumber
theorem Five.Example.free : W.CliqueFree 3
theorem Five.Example.count : W.edgeSet.ncard = 405
theorem Five.Example.lower {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m

-- Unconditional cross-edge pricing bound behind the upper bound (s = R.card, see Statement.md)
theorem Five.surplus (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1)

-- Conditional exact threshold at n = 46
theorem Five.exact46 (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406
```

The witness facts `chrom`, `free` and `count` are proved in `Five/Structure.lean` and enter through `Five.Example.lower`; the five compared statements are `Five.exact46`, `Five.descend`, `Five.Example.lower`, `Five.smallSides` and `Five.surplus`.

### Scope honesty

- **Proved here, unconditionally:** `Five.surplus`, `Five.smallSides`, `Five.descend` and `Five.Example.lower` (hence `406 ≤ f_5(46)` and `f_5(46) ≤ 405 + 1` under the independence hypothesis, together with the descent).
- **Proved here, conditionally:** `Five.exact46`, i.e. `IsLeast (thresholds 5 46) 406`, under the explicit hypothesis `426 ∈ Erdos1011.thresholds 5 47`, which is not imported.
- **Not proved here:** `f_5(n)` for `25 ≤ n ≤ 45`, the general statement `erdos_1011`, and the order-47 theorem itself.

### Proof overview

See [`Statement.md`](Statement.md) for the complete mathematical write-up. In brief:

1. **Cross-edge pricing (`Five.thin`, `Five.reduce`, `Five.price`, `Five.ordered`, `Five.surplus`):** For any triangle-free graph $G$ with $\chi(G) \ge 5$, choose disjoint independent sets $P, Q$ maximizing $|P| + |Q|$, and set $R = V \setminus (P \cup Q)$, $s = |R|$. Because $\chi(G) \ge 5$, $R$ cannot be covered by two independent sets (`Five.Best.notTwo`), so every edge has residual label sum at most $s - 1$ (`Five.pair_lt`) and every independent subset of $R$ has size at most $s - 3$ (`Five.ind_small`). Maximality gives expansion on both sides (`Five.Best.expand`), which thins to an expanding subset of size at most $s$ (`Five.thin`) without appealing to Hall's theorem. Pricing cross-edges against $|P||Q|$ shows that for $s \ge 8$, the number of edges not wholly inside $R$ is at most $|P||Q| + s(s - 4) - 1$ (`Five.surplus`).
2. **Degree-sum inequality (`Five.square_bound`, `Five.smallSides`):** For any graph on $v$ vertices where every edge has endpoint degree sum at most $m$, and any integer $k \ge 0$, $(4k + 2 - m)\sum d \le 2vk(k+1)$. At $n = 46$ with $\alpha(G) \le 19$, we have $s \ge 8$. For $s \ge 11$, applying the inequality globally with $m = 35, k = 17$ forces $\sum d < 812$; for $s \in \{8, 9, 10\}$, combining $|P||Q| \le \lfloor (46 - s)^2 / 4 \rfloor$, the cross-edge surplus $s(s-4)-1$, and the residual degree-sum bound inside $R$ with $m = s - 1$ yields $\sum d \le 811$, so $|E(G)| \le 405$.
3. **One-step descent (`Five.joinOne`, `Five.descend`):** If $G$ on `Fin 46` has an independent set $A$ of size $\ge 20$, adjoining a new vertex adjacent precisely to $A$ yields a $47$-vertex triangle-free graph (`Five.join_free`) with chromatic number $\ge 5$ and at least $|E(G)| + 20$ edges (`Five.joined_count`). Thus $|E(G)| \ge 406$ produces $\ge 426$ edges at order $47$, contradicting `426 ∈ Erdos1011.thresholds 5 47`.
4. **Sharpness witness (`Five.Example`):** Three Mycielski steps from $K_2$ produce a $23$-vertex, $71$-edge triangle-free $5$-chromatic graph (`Five.Example.H`); blowing up the final apex (degree $11$) by $14$ copies and the adjacent previous-apex shadow (degree $6$) by $9$ copies yields a $46$-vertex triangle-free $5$-chromatic graph `Five.Example.W` with $71 + 14 \cdot 11 + 9 \cdot 6 + 14 \cdot 9 = 405$ edges, matching the double-Mycielski construction used by Kitamura and Agrawal.

## Standalone finite checker

In addition to the Lean 4 proof (which is completely self-contained and does not depend on Python), the repository includes `generate.py`, `certificate.json`, and an independent standalone checker `check.py` (with zero generator imports) that independently checks the $46$-vertex, $405$-edge witness graph, its triangle-freeness, non-$4$-colourability on the $23$-vertex core, $5$-colourability on all $46$ vertices, exact integer pricing and degree-sum tables for $s \in \{8, 9, 10\}$, and negative-control self-tests (`python3 -O check.py --self-test`).

## Prior work

Checked on 20 December 2026 across [`erdosproblems.com/1011`](https://www.erdosproblems.com/1011), [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems), [`erdosproblemaday.com/problem/1011`](https://erdosproblemaday.com/problem/1011), [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), GitHub repositories and code search, the [Palomar Registry](https://palomar-registry.org/), arXiv, and web search:

- **P. Erdős (1971),** *Some unsolved problems in graph theory and combinatorial analysis*, Combinatorial Mathematics and its Applications (Oxford, 1969), pp. 97–109. Posed the problem of determining $f_r(n)$.
- **Mantel / Turán ($r = 2$) and P. Erdős & T. Gallai (1962, $r = 3$):** $f_2(n) = \lfloor n^2 / 4 \rfloor + 1$ ($n \ge 2$) and $f_3(n) = \lfloor (n - 1)^2 / 4 \rfloor + 2$.
- **M. Simonovits (1974),** *Extremal graph problems with symmetrical extremal graphs. Additional chromatic conditions*, Discrete Math. 7, 349–376; **E. Davies & F. Illingworth (2022)**; **Z. Hefty, P. Horn, D. King & F. Pfender (2025):** asymptotic form $f_r(n) = n^2/4 - g(r)n/2 + O(1)$ with $g(r) \asymp r^2 \log r$.
- **S. Ren, J. Wang, S. Wang & W. Yang (2024/2025),** *Extremal triangle-free graphs with chromatic number at least four* ([arXiv:2404.07486](https://arxiv.org/abs/2404.07486)). Proved $f_4(n) = \lfloor (n - 3)^2 / 4 \rfloor + 6$ for sufficiently large $n$.
- **T. R. Jensen & G. F. Royle (1995)** and **J. Goedgebeur (2020),** *On minimal triangle-free 6-chromatic graphs* ([arXiv:1707.07581](https://arxiv.org/abs/1707.07581), *J. Graph Theory* 93, 34–48). Established that the smallest triangle-free $5$-chromatic graph has $22$ vertices ($f_5(n) = 0$ for $n \le 21$) and enumerated triangle-free $5$-chromatic graphs through order $24$, yielding maximum edge counts $72, 80, 88$ at $n = 22, 23, 24$ ($f_5(22) = 73, f_5(23) = 81, f_5(24) = 89$).
- **K. Kitamura (`KitaKen1/erdos-1011-lean`, Sep 2026):** Lean 4 formalizations determining $f_4(n)$ for all $n \in \mathbb{N}$ and $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6 = \lfloor n^2 / 4 \rfloor - 3n + 15$ for all $n \ge 80$.
- **P. Agrawal (`prabhavag/erdos-1011-five-colour` commit `6cb08e892d89f24cc06ef20e1d5664482f6b8277`, `prabhavag/formal-maths`, Palomar Registry `PALOMAR-2026-11-28-000008`, Nov 2026; recorded in `formal-conjectures` PR #8463, Dec 2026):** Lean 4 formalization extending $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6$ down to all $n \ge 47$, giving in particular $426 \in \mathrm{Erdos1011.thresholds}\;5\;47$.
- **S. Bendkule (`erdosproblemaday.com/submission/v77sw4`, Dec 2026):** partial analysis on the $r = 4$ case ($f_4(15), f_4(16)$ and threshold reductions in Ren–Wang–Wang–Yang).
- **`sealionking/erdos1011-formalization` (Dec 2026):** Lean 4 formalization verifying that every triangle-free graph on $5 \le n \le 15$ vertices is $4$-colourable ($f_5(n) = 0$ for $n \le 15$).
- **Scope gap remaining open:** Neither this repository nor the prior works listed above settle $f_5(n)$ for $25 \le n \le 45$ or the general Erdős Problem #1011.

## Repository layout

- `Challenge.lean` — the five headline statements with `sorry`, over Mathlib only: `Erdos1011.thresholds` and the seven project definitions the statements reach (`Ind`, `nb`, `cut`, `hit`, `Exp`, `Cost`, `NoTwo`) copied word for word, each in the `variable` context of its source block.
- `Solution.lean` — the public theorems `Five.surplus`, `Five.smallSides`, `Five.descend`, `Five.Example.lower` and `Five.exact46`, declared from their backing `*_thm` theorems with the statements of `Challenge.lean`.
- `Five.lean` — root module importing `Five.Pin` and `Five.Structure`.
- `Five/Pin.lean` — verbatim `Erdos1011.thresholds` definition from `google-deepmind/formal-conjectures` plus transfer lemmas.
- `Five/Structure.lean` — full Lean 4 proof: `surplus_thm`, `smallSides_thm`, `descend_thm`, `lower_thm` and `exact46_thm`, with the supporting lemmas and the witness graph.
- `Statement.md` — human-readable mathematical proof and theorem summary.
- `generate.py`, `certificate.json`, `check.py` — independent Python generator, finite witness/table data, and standalone checker with negative-control self-tests.
- `tools/lean_gate.py`, `tools/leanlex.py`, `tools/lean/GateAudit.lean` — source-scan, `leanchecker` replay, and out-of-band axiom audit scripts.
- `tools/check_statements.py` — text check that `Challenge.lean` copies the definitions word for word and that its five statements are those of `Solution.lean` and of the backing theorems.
- `tools/lean/CheckStatement.lean` — kernel-checked declarations that the five public theorems have the expected types, plus `#print axioms` for each.
- `comparator.json` — the Comparator configuration: modules `Challenge`/`Solution`, the five theorem names, the three standard axioms.
- `formalization.yaml` — registry metadata (formalization.yaml v0.4).
- `verify.sh` — end-to-end single-command verification script.
- `.github/workflows/verify.yml` — GitHub Actions CI workflow running `verify.sh`.
- `.github/workflows/palomar-preflight.yml` — Palomar's reusable mechanical-preflight workflow, pinned to `PalomarRegistry/PalomarSubmission@c18d9ea8e9c24a9e334bc0e6c0900b241162ea92` (advisory; not a registry submission).
- `CITATION.cff`, `LICENSE`, `NOTICE` — citation and Apache-2.0 licensing/attribution files.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3.10+:

```sh
./verify.sh
```

`verify.sh` performs:

1. `python3 -I -B tools/check_statements.py` — checks that `Challenge.lean` copies `Erdos1011.thresholds` and the seven project definitions word for word, and that the five statements are identical in `Challenge.lean`, `Solution.lean` and the backing theorems of `Five/Structure.lean` (including any `omit` line).
2. Prebuilt Mathlib cache retrieval (`lake exe cache get`) when `.lake/packages/mathlib/.lake/build` is not already present, then `lake env lean Challenge.lean` — must elaborate with exactly five `declaration uses 'sorry'` warnings and no other diagnostic.
3. Single-threaded Lean build (`LEAN_NUM_THREADS=1`) of `Five` and `Solution`.
4. `tools/lean_gate.py` audit across `Five`, `Solution`, and all 49 theorem declarations (the 44 of the proof modules and the five public theorems): heuristic source scan (checking for `sorry`, `admit`, `native_decide`, `axiom`, metaprogramming, and compiler-option flags), `lake-manifest.json` pinned-revision verification, `leanchecker` kernel replay of all local modules, and out-of-band axiom audit (`tools/lean/GateAudit.lean`).
5. `lake env lean tools/lean/CheckStatement.lean` — confirms in the Lean kernel (by declarations the kernel has to accept) that each of the five public theorems has the expected type, and lists the axioms it depends on.
6. Byte-for-byte regeneration check of `certificate.json` via `generate.py`.
7. Independent standalone finite verification and negative-control self-tests (`python3 -O check.py --self-test`).

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. A push to `main` also runs Palomar's mechanical preflight (`.github/workflows/palomar-preflight.yml`), which is advisory and is not a registry submission. An independent verifier may also run their own copy of the audit scripts against the Lean sources, and `lake comparator --config comparator.json` against a built `Challenge` and `Solution`.

## AI involvement

This formalization was developed with AI assistance for proof search, Lean 4 formalization, and independent cross-model blind mathematical and statement review. The version 0.2.0 port to Lean v4.37.0 and the module system, the `Challenge.lean`/`Solution.lean` pair, `comparator.json`, the registry metadata and the preflight workflow were made by a GLM 5.4 session; they were checked by the same mechanical gate, by the textual identity check in `verify.sh`, and by `lake comparator`, and no separate agent statement check was made of them. Nicolas Fernando Martini (`rolottr`) reviewed the results, prior-work record, and release packaging and authorized publication.

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`) and to Lean's module system: every Lean file starts with `module`, every import is public, and every file with declarations exports them with `@[expose] public section`; `tools/lean/GateAudit.lean` makes `main` public for `lean --run`. A normalized diff of every Mathlib name the proofs use between the two Mathlib checkouts showed no change of statement. The `unusedSectionVars` warnings of the 0.1.0 build are fixed without touching a proof body: `thin`, `swapCost` and `Best.expand` now `omit` instance variables that their statements and proofs do not use (their statements lose only unused `[DecidableRel G.Adj]` or `[DecidableEq V]` binders and are otherwise the same).
- Added `Challenge.lean` (Mathlib-only: the pinned `Erdos1011.thresholds` definition, the seven project definitions the statements reach, and the five headline statements with `sorry`), `Solution.lean` (proves them from the project files), `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow.
- The five headline theorems keep their public names `Five.surplus`, `Five.smallSides`, `Five.descend`, `Five.Example.lower` and `Five.exact46`, now declared in `Solution.lean`; their proofs are `surplus_thm`, `smallSides_thm`, `descend_thm`, `Five.Example.lower_thm` and `Five.exact46_thm` in `Five/Structure.lean`, with the same statements as before.
- `verify.sh` additionally checks the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files, elaborates `Challenge.lean` (exactly five `sorry` warnings), runs the gate on `Solution` as well (49 audited declarations), and runs the kernel type check `tools/lean/CheckStatement.lean`.
- `lakefile.toml`: `defaultTargets` name `Five` together with `Challenge` and `Solution`.
- Corrected the author metadata to Nicolas Fernando Martini (the 0.1.0 files carried a wrong name).

The mathematics and the informal account above are unchanged.

## License

Licensed under the [Apache License, Version 2.0](LICENSE). Copyright 2026 Nicolas Fernando Martini. See [`NOTICE`](NOTICE) for third-party attribution to `google-deepmind/formal-conjectures` (`Five/Pin.lean`).
