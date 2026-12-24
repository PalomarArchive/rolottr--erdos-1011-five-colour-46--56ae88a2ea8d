module

public import Five.Structure
public import From47

/-!
# Bridge (Erdős Problem #1011)

The order-47 input of the published descent, supplied by the registered proof.

`From47` is the public module of `prabhavag/erdos-1011-five-colour` (Palomar Registry
`PALOMAR-2026-11-28-000008`), pinned in `lakefile.toml`. It declares
`Erdos1011.Five.exact_ge47 : ∀ {n : ℕ}, 47 ≤ n → IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6)`
over the same constant `Erdos1011.thresholds` that `Five/Pin.lean` imports.

`at47_thm` is the `n = 47` instance of that theorem, stated as the membership
`426 ∈ Erdos1011.thresholds 5 47` (a least element is a member). It is a result of the registered
proof, not of this repository, and it is not one of the compared theorems; it serves only as the
input that `exact46_thm` of `Five/Structure.lean` needs for the unconditional order-46 threshold
`exact46_bridge_thm`. The conditional implication `426 ∈ Erdos1011.thresholds 5 47 →
IsLeast (Erdos1011.thresholds 5 46) 406` needs nothing from here: it is `exact46_thm` itself.
-/

@[expose] public section

open SimpleGraph

namespace Five

/-- The order-47 threshold as a membership: the `n = 47` instance of the imported theorem. -/
theorem at47_thm : 426 ∈ Erdos1011.thresholds 5 47 := by
  have h := Erdos1011.Five.exact_ge47 (n := 47) (by decide)
  have e : (47 - 6) ^ 2 / 4 + 6 = 426 := by decide
  rw [e] at h
  exact h.1

/-- The exact five-colour triangle threshold at order 46, unconditional. -/
theorem exact46_bridge_thm : IsLeast (Erdos1011.thresholds 5 46) 406 :=
  exact46_thm at47_thm

end Five

end
