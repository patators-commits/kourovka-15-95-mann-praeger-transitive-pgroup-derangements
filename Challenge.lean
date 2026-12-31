module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kourovka.«15.95»

/-- **Jordan's Derangement Theorem for Finite Transitive Permutation Groups:**
every finite group `G ≤ Equiv.Perm Ω` acting transitively on a nontrivial type `Ω` contains at
least one fixed-point-free element (`∀ ω : Ω, g • ω ≠ ω`). -/
theorem exists_derangement_of_transitive
    (Ω : Type*) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (htr : MulAction.IsPretransitive G Ω) :
    ∃ g : G, ∀ ω : Ω, g • ω ≠ ω := by
  sorry

/-- **Prime Divisibility of Degree for Finite Transitive `p`-Groups:**
if a finite `p`-group `G ≤ Equiv.Perm Ω` acts transitively on a nontrivial type `Ω`, then `Ω` is
finite and `p ∣ Nat.card Ω`. -/
theorem dvd_card_of_transitive_isPGroup
    (Ω : Type*) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω) :
    p ∣ Nat.card Ω := by
  sorry

/-- **Unconditional Resolution of Mann–Praeger (`Kourovka 15.95`) for Regular / Semiregular Actions:**
if every non-identity element of `G` is fixed-point-free on `Ω`, then `Monoid.exponent G = p` across
all primes `p`. -/
theorem kourovka_15_95.variants.regular
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω)
    (hreg : ∀ g : G, g ≠ 1 → ∀ ω : Ω, g • ω ≠ ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  sorry

/-- **Unconditional Resolution of Mann–Praeger (`Kourovka 15.95`) for All Abelian Transitive `p`-Groups:**
every commutative finite transitive `p`-group `G ≤ Equiv.Perm Ω` whose fixed-point-free elements have
order `p` satisfies `Monoid.exponent G = p` across all primes `p`. -/
theorem kourovka_15_95.variants.abelian
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (hcomm : ∀ a b : G, a * b = b * a)
    (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  sorry

/-- **Unconditional Resolution of Mann–Praeger (`Kourovka 15.95`) for Prime Degree (`Nat.card Ω = p`):** -/
theorem kourovka_15_95.variants.prime_degree
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω)
    (hdeg : Nat.card Ω = p)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  sorry

/-- **Mann–Praeger Theorem (`J. Algebra 1996`) — Complete Unconditional Resolution of `Kourovka 15.95`
for `p = 2`:**
every finite transitive `2`-group `G ≤ Equiv.Perm Ω` (`Nontrivial Ω`) whose fixed-point-free elements
all have order `2` is elementary abelian of exponent `2` (`Monoid.exponent G = 2`). -/
theorem kourovka_15_95.variants.p_eq_two
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (hG : IsPGroup 2 G) (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = 2) :
    Monoid.exponent G = 2 := by
  sorry

/-- **Mann–Praeger Theorem (`J. Algebra 1996`) — Complete Unconditional Resolution of `Kourovka 15.95`
for `p = 3`:**
every finite transitive `3`-group `G ≤ Equiv.Perm Ω` (`Nontrivial Ω`) whose fixed-point-free elements
all have order `3` has exponent `3` (`Monoid.exponent G = 3`). -/
theorem kourovka_15_95.variants.p_eq_three
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (hG : IsPGroup 3 G) (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = 3) :
    Monoid.exponent G = 3 := by
  sorry

end Kourovka.«15.95»
