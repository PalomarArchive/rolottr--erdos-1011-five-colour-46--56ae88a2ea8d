# Order-46 Five-Colour Triangle Threshold: Descent, Sharpness Witness and Order-47 Bridge (Erdős Problem #1011)

**Version 0.3.0** (Lean and Mathlib `v4.37.0`, Lean's module system; the seven compared theorems are stated in `Five46/Challenge.lean` and declared in `Five46/Solution.lean` for registry comparison). The general [Erdős Problem #1011](https://www.erdosproblems.com/1011) (determining $f_r(n)$ for all $r$ and $n$) remains **open**. For $r = 5$ the values at $25 \le n \le 43$ remain open, and $n = 44$ and $n = 45$ are claimed by a record of 24 December 2026 (H. Kim, [Zenodo 10.5281/zenodo.25587089](https://zenodo.org/records/25587089); not checked here). This repository formalizes and kernel-verifies in Lean 4 the exact order-$46$ threshold for $r = 5$, **unconditionally**: $406$ is the least number of edges that forces a triangle in every 46-vertex graph of chromatic number at least 5.

**Evidence.** Kernel-verified: `./verify.sh` runs the Lean 4 gate (`RESULT: PASS`: source scan, `lake build`, pinned packages, `leanchecker` replay of every local module, and an out-of-band axiom audit whose every declaration uses only `propext`, `Classical.choice` and `Quot.sound`), a kernel check of the seven public statements, and `lake comparator`; replays of the exported proofs by two independent kernels (`con-ron`, `nanoda`) are recorded in the release notes. Reviewed on 24 December 2026 by two independent reviews from another model family, a proof-blind statement check and a cross-family blind adversarial review; both found the mathematics, the Lean proofs and the verification sound, and their findings are addressed in this version. This version has not been re-reviewed, and no human expert has reviewed the Lean source.

The order-47 input that version 0.1.0 and 0.2.0 left as an explicit hypothesis is now supplied by a kernel-checked bridge into the registered proof of that order-47 theorem:

- **Imported, not ours:** `prabhavag/erdos-1011-five-colour` at commit `0eb5c08ac5909a32636510b4889da15cab99e0dc`, the Lean 4 formalization by Prabhav Agrawal of the five-colour threshold for every $n \ge 47$ (Palomar Registry [`PALOMAR-2026-11-28-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000008), recorded in `google-deepmind/formal-conjectures` PR #8463). It is a pinned Lake dependency, used unmodified.
- **The bridge (`Five/Bridge.lean`):** that package declares `Erdos1011.Five.exact_ge47 : ∀ {n}, 47 ≤ n → IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6)` over the same constant `Erdos1011.thresholds` that `Five/Pin.lean` imports from it. Its $n = 47$ instance is the membership `Five.at47_thm : 426 ∈ Erdos1011.thresholds 5 47`, checked by the kernel. It states membership only, it is a result of the registered proof, and it is an input to the proof of `Five.exact46` rather than one of the compared theorems.
- **Theorems of this repository alone (`Five/Structure.lean`, `Five/Sides47.lean`), proved over Mathlib:**
  1. **Sharpness witness (`Five.Example.lower`):** an explicit $46$-vertex triangle-free simple graph `Five.Example.W` with chromatic number $\ge 5$ (`Five.Example.chrom`), triangle-freeness (`Five.Example.free`), and exactly $405$ edges (`Five.Example.count`), proving $406 \le m$ for every $m \in \mathrm{Erdos1011.thresholds}\;5\;46$.
  2. **Small-independence upper bound (`Five.smallSides`):** every triangle-free simple graph on `Fin 46` with chromatic number $\ge 5$ and independence number $\le 19$ has at most $405$ edges (via the general cross-edge pricing theorem `Five.surplus` and degree-sum bound `Five.square_bound`).
  3. **Sides at order 47 (`Five.sides47`, new in 0.3.0):** every triangle-free simple graph on `Fin 47` with chromatic number $\ge 5$ whose maximal pair of disjoint independent sets leaves at least $8$ vertices has at most $424$ edges. It uses only `Five.surplus` and `Five.square_bound`.
  4. **One-step descent (`Five.descend`):** `426 ∈ Erdos1011.thresholds 5 47 → 406 ∈ Erdos1011.thresholds 5 46`.
  5. **Conditional form (`Five.exact46_of_at47`):** `426 ∈ Erdos1011.thresholds 5 47 → IsLeast (Erdos1011.thresholds 5 46) 406`. This is the statement that `Five.exact46` carried in versions 0.1.0 and 0.2.0; it is an implication that needs nothing from the imported proof, and it is a corollary of the unconditional theorem.
- **From the imported theorem:** `Five.exact46 : IsLeast (Erdos1011.thresholds 5 46) 406`, the descent and the witness combined with `Five.at47_thm`. It is the only compared theorem that depends on the registered proof.

**What is not claimed.** The order-47 theorem itself (it is Prabhav Agrawal's); $f_5(n)$ for $25 \le n \le 45$, of which $25 \le n \le 43$ remain open and $44$, $45$ are claimed by the record of 24 December 2026; the general statement `erdos_1011`; any priority over that record, which states that the order-46 case was recorded earlier by the author of this repository and is cited here without being checked.

**Author:** Nicolas Fernando Martini ([`rolottr`](https://github.com/rolottr))  
**Upstream definition:** `Erdos1011.thresholds`, imported from the registered package, which reproduces it word for word from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1011.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (source file SHA-256 `0bccc86aec1596385ff60a7140308ddd0f365b7e0725e478e4f7584e62297cb6`); `Five46/Challenge.lean` repeats it from Mathlib alone and `tools/check_statements.py` compares the two texts.  
**Prior work note:** Prior literature and Lean 4 formalizations determine $f_2(n)$, $f_3(n)$, $f_4(n)$ for all $n$, $f_5(n)$ for $n \le 24$, and $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6$ for $n \ge 47$. On 24 December 2026 a Zenodo record by Heochang Kim claimed the exact values at orders 44 and 45 with Lean 4 upper bounds (see **Prior work**). No earlier public proof or formalization of `IsLeast (Erdos1011.thresholds 5 46) 406` without a hypothesis, or of the descent, was found on 20 December 2026 and on 24 December 2026 (live recheck at 16:33 UTC, completed by a web search run by hand) in the sources checked; that record states that the order-46 case "was recorded earlier by Nicolas Fernando Martini".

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

`Five/Pin.lean` imports this namespace's one definition from the module `Thresholds` of the registered package, which preserved the `open SimpleGraph` command and the definition word for word, and adds two local transfer lemmas (`Erdos1011.upper_transfer` and `Erdos1011.lower_transfer`). `Five46/Challenge.lean` repeats the definition word for word, so that it depends on Mathlib only.

## Main Lean 4 theorems

All theorem declarations across `Five.Pin`, `Five.Structure`, `Five.Sides47` and `Five.Bridge` compile with Lean `v4.37.0` / Mathlib `v4.37.0`, pass kernel replay via `leanchecker`, and pass an out-of-band axiom audit (`tools/lean_gate.py` / `tools/lean/GateAudit.lean`) with zero `sorry`, zero `admit`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The seven compared theorems are declared in `Five46/Solution.lean` from their backing theorems of those files; the same statements are left as `sorry` in the Mathlib-only `Five46/Challenge.lean`, which is what a registry's Comparator checks `Five46/Solution.lean` against (`comparator.json` names the seven).

```lean
-- Unconditional small-independence upper bound at n = 46
theorem Five.smallSides {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) :
    G.edgeSet.ncard ≤ 405

-- Unconditional bound at n = 47 for residual sizes at least 8
theorem Five.sides47 {G : SimpleGraph (Fin 47)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) {P Q R : Finset (Fin 47)} (hl : Ind G P) (hr : Ind G Q)
    (hd : Disjoint P Q) (hrest : R = univ \ (P ∪ Q))
    (hbest : ∀ X Y : Finset (Fin 47), Ind G X → Ind G Y → Disjoint X Y →
      X.card + Y.card ≤ P.card + Q.card)
    (hs : 8 ≤ R.card) : G.edgeSet.ncard ≤ 424

-- Unconditional one-step descent from n = 47 to n = 46
theorem Five.descend (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46

-- Unconditional 405-edge triangle-free 5-chromatic witness on Fin 46
theorem Five.Example.chrom : 5 ≤ W.chromaticNumber
theorem Five.Example.free : W.CliqueFree 3
theorem Five.Example.count : W.edgeSet.ncard = 405
theorem Five.Example.lower {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m

-- Unconditional cross-edge pricing bound behind the upper bounds (s = R.card);
-- Cost G P Q R is cut G P Q + cut G P R + cut G Q R, the sum of the adjacency
-- counts from P to Q, from P to R and from Q to R
theorem Five.surplus (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1)

-- Unconditional exact threshold at n = 46 (the only compared theorem that
-- uses the imported order-47 theorem, through Five.at47_thm)
theorem Five.exact46 : IsLeast (Erdos1011.thresholds 5 46) 406

-- The conditional form of versions 0.1.0 and 0.2.0 (proved over Mathlib alone)
theorem Five.exact46_of_at47 (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406

-- The order-47 input, in Five/Bridge.lean: the n = 47 instance of the imported
-- theorem, stated as a membership; a result of the registered proof, not compared
theorem Five.at47_thm : 426 ∈ Erdos1011.thresholds 5 47
```

The witness facts `chrom`, `free` and `count` are proved in `Five/Structure.lean` and enter through `Five.Example.lower`; the seven compared statements are `Five.exact46`, `Five.sides47`, `Five.exact46_of_at47`, `Five.descend`, `Five.Example.lower`, `Five.smallSides` and `Five.surplus`.

### Proof overview

See [`Statement.md`](Statement.md) for the complete mathematical write-up. In brief:

1. **Cross-edge pricing (`Five.thin`, `Five.reduce`, `Five.price`, `Five.ordered`, `Five.surplus`):** For any triangle-free graph $G$ with $\chi(G) \ge 5$, choose disjoint independent sets $P, Q$ maximizing $|P| + |Q|$, and set $R = V \setminus (P \cup Q)$, $s = |R|$. Because $\chi(G) \ge 5$, $R$ cannot be covered by two independent sets (`Five.Best.notTwo`), so every edge has residual label sum at most $s - 1$ (`Five.pair_lt`) and every independent subset of $R$ has size at most $s - 3$ (`Five.ind_small`). Maximality gives expansion on both sides (`Five.Best.expand`), which thins to an expanding subset of size at most $s$ (`Five.thin`) without appealing to Hall's theorem. Pricing cross-edges against $|P||Q|$ shows that for $s \ge 8$, the number of edges not wholly inside $R$ is at most $|P||Q| + s(s - 4) - 1$. The theorem `Five.surplus` is stated for arbitrary vertex sets $P, Q, R$ through the sum `Cost G P Q R = cut G P Q + cut G P R + cut G Q R` of adjacency counts, which is that number of edges when $P$, $Q$ are the two independent sets of the maximal pair and $R$ is the rest of the vertices.
2. **Degree-sum inequality (`Five.square_bound`, `Five.smallSides`, `Five.sides47`):** For any graph on $v$ vertices where every edge has endpoint degree sum at most $m$, and any integer $k \ge 0$, $(4k + 2 - m)\sum d \le 2vk(k+1)$. At $n = 46$ with $\alpha(G) \le 19$, we have $s \ge 8$. For $s \ge 11$, applying the inequality globally with $m = 35, k = 17$ forces $\sum d < 812$; for $s \in \{8, 9, 10\}$, combining $|P||Q| \le \lfloor (46 - s)^2 / 4 \rfloor$, the cross-edge surplus $s(s-4)-1$, and the residual degree-sum bound inside $R$ with $m = s - 1$ yields $\sum d \le 811$, so $|E(G)| \le 405$. At $n = 47$ the same two bounds with $s \ge 8$ give $\sum d \le 846$ for $s \ge 11$ ($m = 36$, $k = 17$) and $\sum d \le 849$ for $s = 8, 9, 10$, so $|E(G)| \le 424$.
3. **One-step descent (`Five.joinOne`, `Five.descend`):** If $G$ on `Fin 46` has an independent set $A$ of size $\ge 20$, adjoining a new vertex adjacent precisely to $A$ yields a $47$-vertex triangle-free graph (`Five.join_free`) with chromatic number $\ge 5$ and at least $|E(G)| + 20$ edges (`Five.joined_count`). Thus $|E(G)| \ge 406$ produces $\ge 426$ edges at order $47$, contradicting `426 ∈ Erdos1011.thresholds 5 47`.
4. **Bridge (`Five.at47_thm`, `Five.exact46`):** the imported theorem at $n = 47$ gives the membership `426 ∈ Erdos1011.thresholds 5 47`; with the descent and the witness it gives the least element `406`. The order-47 bound cannot be replaced by a descent from order 48 (`T(5,48) = 447` leaves $426$ edges at order 47) and `Five.sides47` does not reach the 425-edge graph of order 47, whose maximal pair of disjoint independent sets has sizes 20 and 21 and leaves six vertices.
5. **Sharpness witness (`Five.Example`):** Three Mycielski steps from $K_2$ produce a $23$-vertex, $71$-edge triangle-free $5$-chromatic graph (`Five.Example.H`); blowing up the final apex (degree $11$) by $14$ copies and the adjacent previous-apex shadow (degree $6$) by $9$ copies yields a $46$-vertex triangle-free $5$-chromatic graph `Five.Example.W` with $71 + 14 \cdot 11 + 9 \cdot 6 + 14 \cdot 9 = 405$ edges, matching the double-Mycielski construction used by Kitamura and Agrawal.

## Standalone finite checker

In addition to the Lean 4 proof, the repository includes `generate.py`, `certificate.json`, and an independent standalone checker `check.py` (with zero generator imports) that independently checks the $46$-vertex, $405$-edge witness graph, its triangle-freeness, non-$4$-colourability on the $23$-vertex core, $5$-colourability on all $46$ vertices, exact integer pricing and degree-sum tables for $s \in \{8, 9, 10\}$, and negative-control self-tests (`python3 -O check.py --self-test`). The order-47 input is not re-checked in Python; it rests on the imported Lean proof.

## Prior work

Checked on 20 December 2026 and on 24 December 2026 (live recheck at 16:33 UTC) across [`erdosproblems.com/1011`](https://www.erdosproblems.com/1011), [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems), [`erdosproblemaday.com/problem/1011`](https://erdosproblemaday.com/problem/1011), [`erdosproblems.ai/problems/1011`](https://erdosproblems.ai/problems/1011) (status open), [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (file and pull requests), GitHub repositories and code search, the [Palomar Registry](https://palomar-registry.org/), arXiv, Zenodo, OEIS, and a web search (run by hand on 24 December 2026):

- **P. Erdős (1971),** *Some unsolved problems in graph theory and combinatorial analysis*, Combinatorial Mathematics and its Applications (Oxford, 1969), pp. 97–109. Posed the problem of determining $f_r(n)$.
- **Mantel / Turán ($r = 2$) and P. Erdős & T. Gallai (1962, $r = 3$):** $f_2(n) = \lfloor n^2 / 4 \rfloor + 1$ ($n \ge 2$) and $f_3(n) = \lfloor (n - 1)^2 / 4 \rfloor + 2$.
- **M. Simonovits (1974),** *Extremal graph problems with symmetrical extremal graphs. Additional chromatic conditions*, Discrete Math. 7, 349–376; **E. Davies & F. Illingworth (2022)**; **Z. Hefty, P. Horn, D. King & F. Pfender (2025):** asymptotic form $f_r(n) = n^2/4 - g(r)n/2 + O(1)$ with $g(r) \asymp r^2 \log r$.
- **S. Ren, J. Wang, S. Wang & W. Yang (2024/2025),** *Extremal triangle-free graphs with chromatic number at least four* ([arXiv:2404.07486](https://arxiv.org/abs/2404.07486)). Proved $f_4(n) = \lfloor (n - 3)^2 / 4 \rfloor + 6$ for sufficiently large $n$.
- **T. R. Jensen & G. F. Royle (1995)** and **J. Goedgebeur (2020),** *On minimal triangle-free 6-chromatic graphs* ([arXiv:1707.07581](https://arxiv.org/abs/1707.07581), *J. Graph Theory* 93, 34–48). Established that the smallest triangle-free $5$-chromatic graph has $22$ vertices ($f_5(n) = 0$ for $n \le 21$) and enumerated triangle-free $5$-chromatic graphs through order $24$, yielding maximum edge counts $72, 80, 88$ at $n = 22, 23, 24$ ($f_5(22) = 73, f_5(23) = 81, f_5(24) = 89$).
- **K. Kitamura (`KitaKen1/erdos-1011-lean`, Sep 2026):** Lean 4 formalizations determining $f_4(n)$ for all $n \in \mathbb{N}$ and $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6 = \lfloor n^2 / 4 \rfloor - 3n + 15$ for all $n \ge 80$.
- **P. Agrawal (`prabhavag/erdos-1011-five-colour`, Nov 2026; Palomar Registry `PALOMAR-2026-11-28-000008`; recorded in `formal-conjectures` PR #8463, Dec 2026):** Lean 4 formalization extending $f_5(n) = \lfloor (n - 6)^2 / 4 \rfloor + 6$ down to all $n \ge 47$, giving in particular $426 \in \mathrm{Erdos1011.thresholds}\;5\;47$. Imported by this repository since version 0.3.0 at commit `0eb5c08ac5909a32636510b4889da15cab99e0dc`.
- **H. Kim ([Zenodo 10.5281/zenodo.25587089](https://zenodo.org/records/25587089), 24 Dec 2026; code `ray-math/proof-records/erdos1011-44-45`):** a record stating the exact maximum edge counts $366$ and $385$ of triangle-free $5$-chromatic graphs on $44$ and $45$ vertices, with the upper bounds formalized in Lean 4; it states that the order-46 case was recorded earlier by the author of this repository and claims no priority for it. Not checked by us.
- **S. Bendkule (`erdosproblemaday.com/submission/v77sw4`, Dec 2026):** partial analysis on the $r = 4$ case ($f_4(15), f_4(16)$ and threshold reductions in Ren–Wang–Wang–Yang).
- **`sealionking/erdos1011-formalization` (Dec 2026):** Lean 4 formalization verifying that every triangle-free graph on $5 \le n \le 15$ vertices is $4$-colourable ($f_5(n) = 0$ for $n \le 15$).
- **Scope gap remaining open:** Neither this repository nor the prior works listed above settle $f_5(n)$ for $25 \le n \le 43$ or the general Erdős Problem #1011; orders $44$ and $45$ are claimed by the record of 24 December 2026.

## Repository layout

- `Five46/Challenge.lean` — the seven compared statements with `sorry`, over Mathlib only: `Erdos1011.thresholds` and the seven project definitions the statements reach (`Ind`, `nb`, `cut`, `hit`, `Exp`, `Cost`, `NoTwo`) copied word for word, each in the `variable` context of its source block.
- `Five46/Solution.lean` — the public theorems `Five.surplus`, `Five.smallSides`, `Five.sides47`, `Five.descend`, `Five.Example.lower`, `Five.exact46` and `Five.exact46_of_at47`, declared from their backing theorems with the statements of `Five46/Challenge.lean`.
- `Five.lean` — root module importing `Five.Pin`, `Five.Structure`, `Five.Sides47` and `Five.Bridge`.
- `Five/Pin.lean` — the `Erdos1011.thresholds` definition imported from the registered package, plus transfer lemmas.
- `Five/Structure.lean` — the proofs of `surplus_thm`, `smallSides_thm`, `descend_thm`, `lower_thm` and `exact46_thm`, with the supporting lemmas and the witness graph.
- `Five/Sides47.lean` — `sides47_thm`: the order-47 bound for residual sizes at least eight, from `surplus_thm` and `square_bound`.
- `Five/Bridge.lean` — `at47_thm` (the order-47 input, a membership) and `exact46_bridge_thm` (the unconditional order-46 threshold).
- `Statement.md` — human-readable mathematical proof and theorem summary.
- `generate.py`, `certificate.json`, `check.py` — independent Python generator, finite witness/table data, and standalone checker with negative-control self-tests.
- `tools/lean_gate.py`, `tools/leanlex.py`, `tools/lean/GateAudit.lean` — source-scan, `leanchecker` replay, and out-of-band axiom audit scripts.
- `tools/check_statements.py` — text check that `Five46/Challenge.lean` copies the definitions word for word, that its seven statements are those of `Five46/Solution.lean` and of the backing theorems, and that `comparator.json` compares exactly those seven under module names no dependency shadows.
- `tools/lean/CheckStatement.lean` — kernel-checked declarations that the seven public theorems have the expected types, plus `#print axioms` for each.
- `comparator.json` — the Comparator configuration: modules `Five46.Challenge` and `Five46.Solution`, the seven theorem names, the three standard axioms. The pair sits under a prefix of this repository because the registered package has top-level `Challenge` and `Solution` modules of its own.
- `formalization.yaml` — registry metadata (formalization.yaml v0.4).
- `verify.sh` — end-to-end single-command verification script.
- `.github/workflows/verify.yml` — GitHub Actions CI workflow running `verify.sh`.
- `.github/workflows/palomar-preflight.yml` — Palomar's reusable mechanical-preflight workflow, pinned to `PalomarRegistry/PalomarSubmission@063828e4d5a13cb3a5f7a5f853b3c320e2d980dc` (advisory; not a registry submission).
- `CITATION.cff`, `LICENSE`, `NOTICE` — citation and Apache-2.0 licensing/attribution files.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, the registered package at `0eb5c08ac5909a32636510b4889da15cab99e0dc`) and Python 3.10+:

```sh
./verify.sh
```

`verify.sh` performs:

1. `python3 -I -B tools/check_statements.py` — checks that `lake-manifest.json` pins the registered package, that `Five46/Challenge.lean` copies `Erdos1011.thresholds` from its `Thresholds.lean` and the seven project definitions from `Five/Structure.lean` word for word, that `Five/Bridge.lean` applies `exact_ge47` at `n = 47` without comparing that instance, that `comparator.json` compares exactly the seven statements under module names no dependency shadows, and that the seven statements are identical in `Five46/Challenge.lean`, `Five46/Solution.lean` and the backing theorems.
2. Prebuilt Mathlib cache retrieval (`lake exe cache get`) when `.lake/packages/mathlib/.lake/build` is not already present, then `lake env lean Five46/Challenge.lean` — must elaborate with exactly seven `declaration uses 'sorry'` warnings and no other diagnostic.
3. Single-threaded Lean build (`LEAN_NUM_THREADS=1`) of `Five` and `Five46.Solution`. The first build also compiles the imported modules of the registered package, which takes a while (several of its modules run finite checks in the kernel). `lakefile.toml` requires the registered package before Mathlib on purpose: Lake lets the revisions inherited from the last requirement take precedence, so Mathlib comes last and the other eight packages keep the revisions of Mathlib `v4.37.0` instead of the older ones in the registered package's own manifest.
4. `tools/lean_gate.py` audit across `Five`, `Five46.Solution`, and all 55 theorem declarations: heuristic source scan, `lake-manifest.json` pinned-revision verification (of Mathlib and of the registered package), `leanchecker` kernel replay of all local modules, and out-of-band axiom audit (`tools/lean/GateAudit.lean`).
5. `lake env lean tools/lean/CheckStatement.lean` — confirms in the Lean kernel (by declarations the kernel has to accept) that each of the seven public theorems has the expected type, and lists the axioms it depends on.
6. `lake comparator --config comparator.json` against the built `Five46.Challenge` and `Five46.Solution`.
7. Byte-for-byte regeneration check of `certificate.json` via `generate.py`.
8. Independent standalone finite verification and negative-control self-tests (`python3 -O check.py --self-test`).

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. A push to `main` also runs Palomar's mechanical preflight (`.github/workflows/palomar-preflight.yml`), which is advisory and is not a registry submission.

The registered package is trusted by its pin like Mathlib: `leanchecker` replays the modules of this repository, and the imported modules are checked by the kernel when they are compiled and by the axiom audit transitively.

## AI involvement

This formalization was developed with AI assistance for proof search, Lean 4 formalization, and independent cross-model blind mathematical and statement review. The version 0.2.0 port to Lean v4.37.0 and the module system, the `Challenge.lean`/`Solution.lean` pair, `comparator.json`, the registry metadata and the preflight workflow were made by a GLM 5.4 session. The version 0.3.0 bridge into the registered order-47 proof, `Five/Sides47.lean` and the unconditional form of `Five.exact46`, and the changes made in response to the reviews of 24 December 2026, were also made by a GLM 5.4 session; the kernel checks, the textual identity check in `verify.sh` and `lake comparator` are what verify them. On 24 December 2026 the candidate was reviewed by two independent Gemini sessions, a proof-blind statement check and a cross-family blind adversarial review; their findings are listed under **Changes in 0.3.0** and are all addressed. Nicolas Fernando Martini (`rolottr`) reviews each version, the prior-work record and the release packaging, and authorizes publication.

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.3.0

- `Five.exact46` is now the unconditional theorem `IsLeast (Erdos1011.thresholds 5 46) 406`. Its former conditional statement is kept as `Five.exact46_of_at47`, proved over Mathlib alone. `Five.descend` is unchanged.
- The order-47 input is supplied in `Five/Bridge.lean` by `Five.at47_thm : 426 ∈ Erdos1011.thresholds 5 47`, the $n = 47$ instance of `Erdos1011.Five.exact_ge47` of `prabhavag/erdos-1011-five-colour`, a pinned Lake dependency (`lakefile.toml`, `lake-manifest.json`). The order-47 theorem is that package's, not this repository's; its instance is an input to `Five.exact46` and is not one of the compared theorems.
- `Five/Pin.lean` no longer declares its own copy of `Erdos1011.thresholds`; it imports the constant from the dependency's `Thresholds` module, so that every theorem speaks about one constant. `Five46/Challenge.lean` still repeats the definition from Mathlib alone, and `tools/check_statements.py` compares its text against the dependency's `Thresholds.lean`.
- New self-contained theorem `Five.sides47` (`Five/Sides47.lean`): at most 424 edges at order 47 once the maximal pair of disjoint independent sets leaves at least eight vertices.
- The Comparator pair moved from `Challenge.lean` and `Solution.lean` to `Five46/Challenge.lean` and `Five46/Solution.lean`: the registered package has top-level modules of those names, and a compared module whose top-level name a dependency also defines is looked for inside that dependency. `comparator.json` compares seven theorems.
- `verify.sh` runs the gate over 55 declarations, the kernel statement check over seven theorems, and `lake comparator`.
- Metadata (`README.md`, `Statement.md`, `NOTICE`, `formalization.yaml`, `CITATION.cff`) describes the dependency, names the open orders $25 \le n \le 43$ and the record of 24 December 2026 for $44$ and $45$, and lists the authors of the cited sources as authors.
- In response to the two reviews of 24 December 2026: the statement of `Five.at47_thm` is described as a membership only; `Five.exact46_of_at47` is declared from `Five/Structure.lean` and described as proved over Mathlib alone; the `Cost` wording states the sum of adjacency counts that `Five.surplus` bounds; `formalization.yaml` carries the 0.3.0 title, the authors of its sources, the pinned commit and registry entry of the registered proof, and the 24 December 2026 record among the related formalizations; and the preflight workflow pins the current `PalomarSubmission` revision.

## License

Licensed under the [Apache License, Version 2.0](LICENSE). Copyright 2026 Nicolas Fernando Martini. See [`NOTICE`](NOTICE) for third-party attribution to the `Erdos1011.thresholds` definition (The Formal Conjectures Authors) and to the imported order-47 proof (Prabhav Agrawal).
