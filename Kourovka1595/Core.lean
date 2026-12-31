module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Group

@[expose] public section

namespace Kourovka.«15.95»

theorem exists_derangement_of_transitive
    (Ω : Type*) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (htr : MulAction.IsPretransitive G Ω) :
    ∃ g : G, ∀ ω : Ω, g • ω ≠ ω := by
  classical
  by_contra hn
  have ex (g : G) : ∃ w : Ω, g • w = w :=
    Classical.byContradiction fun h => hn ⟨g, fun w hw => h ⟨w, hw⟩⟩
  choose f hf using ex
  obtain ⟨a, ha⟩ := exists_ne (f 1)
  choose k hk using fun w : Ω => MulAction.exists_smul_eq G a w
  let u (g : G) := g * k (f g)
  have hu (g : G) : u g • a = f g := by simp only [u, mul_smul, hk, hf]
  have hi : Function.Injective u := by
    intro g h e
    have d := (hu g).symm.trans ((congrArg (fun t : G => t • a) e).trans (hu h))
    unfold u at e
    rw [d] at e
    exact mul_right_cancel e
  obtain ⟨g, e⟩ := Finite.surjective_of_injective hi (k a)
  have d : f g = a := by rw [← hu, e, hk]
  unfold u at e
  rw [d] at e
  have eg : g = 1 := mul_right_cancel (e.trans (one_mul _).symm)
  exact ha (d.symm.trans (congrArg f eg))

theorem dvd_card_of_transitive_isPGroup
    (Ω : Type*) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω) :
    p ∣ Nat.card Ω := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : Ω := Classical.choice inferInstance
  letI : Finite Ω := Finite.of_surjective (fun g : G => g • a) (MulAction.exists_smul_eq G a)
  obtain ⟨t, ht⟩ := exists_derangement_of_transitive Ω G htr
  letI : IsEmpty (MulAction.fixedPoints G Ω) := ⟨fun w => ht w.val (w.property t)⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  letI := Fintype.ofFinite (MulAction.fixedPoints G Ω)
  have hz : Nat.card (MulAction.fixedPoints G Ω) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero_iff.mpr inferInstance
  simpa [Nat.ModEq, hz] using hG.card_modEq_card_fixedPoints Ω

private theorem exponent_of_powers
    {Ω : Type} [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)} [Finite G]
    {p : ℕ} (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ w : Ω, g • w ≠ w) → orderOf g = p)
    (hpow : ∀ g : G, g ^ p = 1) : Monoid.exponent G = p := by
  obtain ⟨g, hg⟩ := exists_derangement_of_transitive Ω G htr
  apply dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow)
  rw [← hfpf g hg]
  exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)

theorem kourovka_15_95.variants.regular
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω)
    (hreg : ∀ g : G, g ≠ 1 → ∀ ω : Ω, g • ω ≠ ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  apply exponent_of_powers htr hfpf
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · rw [← hfpf g (hreg g hg)]
    exact pow_orderOf_eq_one g

theorem kourovka_15_95.variants.abelian
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (hcomm : ∀ a b : G, a * b = b * a)
    (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  apply kourovka_15_95.variants.regular Ω G p hp hG htr _ hfpf
  intro g hg w hw
  apply hg
  apply Subtype.ext
  apply Equiv.ext
  intro v
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G w v
  change g • (k • w) = k • w
  rw [← mul_smul, hcomm g k, mul_smul, hw]

theorem kourovka_15_95.variants.prime_degree
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω)) (p : ℕ) (hp : p.Prime)
    [Finite G] (hG : IsPGroup p G) (htr : MulAction.IsPretransitive G Ω)
    (hdeg : Nat.card Ω = p)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) :
    Monoid.exponent G = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let a : Ω := Classical.choice inferInstance
  letI : Finite Ω := Finite.of_surjective (fun g : G => g • a) (MulAction.exists_smul_eq G a)
  apply kourovka_15_95.variants.regular Ω G p hp hG htr _ hfpf
  intro g hg w hw
  let S := MulAction.stabilizer G w
  let F := MulAction.fixedPoints S Ω
  letI : Nonempty ↥F := ⟨⟨w, fun k => k.property⟩⟩
  have hm := (hG.to_subgroup S).card_modEq_card_fixedPoints Ω
  rw [hdeg] at hm
  have hd : p ∣ Nat.card ↥F := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq, F] using hm.symm
  apply hg
  apply Subtype.ext
  apply Equiv.ext
  intro v
  change g • v = v
  by_contra hn
  have hlt : Nat.card ↥F < Nat.card Ω := by
    letI := Fintype.ofFinite Ω
    letI := Fintype.ofFinite ↥F
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : ↥F → Ω) Subtype.val_injective
    intro hs
    obtain ⟨b, rfl⟩ := hs v
    exact hn (b.property ⟨g, hw⟩)
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.card_pos hd)) (hdeg ▸ hlt)

private theorem central_witness
    {A : Type} [Group A] [Finite A] {p : ℕ} (hp : p.Prime)
    (hA : IsPGroup p A) (a : A) (ha : a ≠ 1) :
    ∃ z : A, z ∈ Subgroup.center A ∧ z ≠ 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have h0 : Nat.card A % p = 0 := by
    letI : IsEmpty (MulAction.fixedPoints A A) :=
      ⟨fun w => ha (mul_right_cancel
        ((show a * w.val = w.val from w.property a).trans (one_mul w.val).symm))⟩
    letI := Fintype.ofFinite (MulAction.fixedPoints A A)
    have hz : Nat.card (MulAction.fixedPoints A A) = 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero_iff.mpr inferInstance
    simpa [Nat.ModEq, hz] using hA.card_modEq_card_fixedPoints A
  letI : SMul A A := ⟨fun t x => t * x * t⁻¹⟩
  letI : MulAction A A := {
    smul := fun t x => t * x * t⁻¹
    one_smul := fun x => by
      change 1 * x * (1 : A)⁻¹ = x
      simp
    mul_smul := fun t u x => by
      change t * u * x * (t * u)⁻¹ = t * (u * x * u⁻¹) * t⁻¹
      simp [mul_assoc]
  }
  let F := MulAction.fixedPoints A A
  have h1 : (1 : A) ∈ F := by
    intro t
    change t * 1 * t⁻¹ = 1
    simp
  letI : Nonempty ↥F := ⟨⟨1, h1⟩⟩
  have hm := hA.card_modEq_card_fixedPoints A
  have hd : p ∣ Nat.card ↥F := by
    rw [Nat.dvd_iff_mod_eq_zero]
    exact (show Nat.card ↥F % p = Nat.card A % p from hm.symm).trans h0
  have hl : 1 < Nat.card ↥F :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hd)
  letI := Fintype.ofFinite ↥F
  rw [Nat.card_eq_fintype_card] at hl
  letI : Nontrivial ↥F := Fintype.one_lt_card_iff_nontrivial.mp hl
  obtain ⟨z, hz⟩ := exists_ne (⟨1, h1⟩ : ↥F)
  refine ⟨z.val, Subgroup.mem_center_iff.mpr ?_, fun e => hz (Subtype.ext e)⟩
  intro t
  have he : t * z.val * t⁻¹ = z.val := z.property t
  exact mul_inv_eq_iff_eq_mul.mp he

private theorem pgroup_filtration
    {A : Type} [Group A] [Finite A] {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) :
    ∃ d : A → ℕ, (∀ x t : A, x ≠ 1 → d (t * x * t⁻¹ * x⁻¹) < d x) ∧
      ∀ S : Subgroup A, S ≠ ⊤ → ∃ H : Subgroup A, S ≤ H ∧ H.Normal ∧ H ≠ ⊤ := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (B : Type) [Group B] [Finite B],
      IsPGroup p B → Nat.card B ≤ n →
      ∃ d : B → ℕ, (∀ x t : B, x ≠ 1 → d (t * x * t⁻¹ * x⁻¹) < d x) ∧
        ∀ S : Subgroup B, S ≠ ⊤ → ∃ H : Subgroup B, S ≤ H ∧ H.Normal ∧ H ≠ ⊤ by
    exact aux (Nat.card A) A hA le_rfl
  intro n
  induction n with
  | zero =>
    intro B _ _ _ hn
    exact (Nat.not_lt_of_ge hn (Nat.card_pos (α := B))).elim
  | succ n ih =>
    intro B _ _ hB hn
    by_cases h : ∀ x : B, x = 1
    · refine ⟨fun _ => 0, fun x _ hx => (hx (h x)).elim, ?_⟩
      intro S hS
      exfalso
      apply hS
      refine le_antisymm le_top ?_
      intro x _
      rw [h x]
      exact S.one_mem
    obtain ⟨a, ha⟩ := not_forall.mp h
    obtain ⟨z, hz, hne⟩ := central_witness hp hB a ha
    let Z := Subgroup.center B
    let f := QuotientGroup.mk' Z
    have fs : Function.Surjective f := QuotientGroup.mk'_surjective Z
    have hker (x : B) : f x = 1 ↔ x ∈ Z := by
      change (x : B ⧸ Z) = 1 ↔ x ∈ Z
      simp only [QuotientGroup.eq_one_iff]
    have hlt : Nat.card (B ⧸ Z) < Nat.card B := by
      letI := Fintype.ofFinite B
      letI := Fintype.ofFinite (B ⧸ Z)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      choose r hr using fun q : B ⧸ Z => fs q
      have hi : Function.Injective r := by
        intro u v e
        exact (hr u).symm.trans ((congrArg f e).trans (hr v))
      apply Fintype.card_lt_of_injective_not_surjective r hi
      intro hs
      have hf : Function.Injective f := by
        intro x y e
        obtain ⟨u, rfl⟩ := hs x
        obtain ⟨v, rfl⟩ := hs y
        rw [hr, hr] at e
        rw [e]
      exact hne (hf (((hker z).mpr hz).trans (map_one f).symm))
    have hQ : IsPGroup p (B ⧸ Z) := by
      intro q
      obtain ⟨x, rfl⟩ := fs q
      obtain ⟨k, hk⟩ := hB x
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    obtain ⟨d, hd, hm⟩ := ih (B ⧸ Z) hQ
      (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hn))
    refine ⟨fun x => if x = 1 then 0 else d (f x) + 1, ?_, ?_⟩
    · intro x t hx
      by_cases he : t * x * t⁻¹ * x⁻¹ = 1
      · simp [he, hx]
      have hfx : f x ≠ 1 := by
        intro e
        have hc : t * x = x * t :=
          Subgroup.mem_center_iff.mp ((hker x).mp e) t
        apply he
        rw [hc]
        simp [mul_assoc]
      simp only [if_neg he, if_neg hx, map_mul, map_inv]
      exact Nat.succ_lt_succ (hd (f x) (f t) hfx)
    · intro S hS
      by_cases e : S.map f = ⊤
      · refine ⟨S, le_rfl, ⟨?_⟩, hS⟩
        intro x hx g
        have hg : f g ∈ S.map f := by
          rw [e]
          exact Subgroup.mem_top _
        obtain ⟨s, hs, hsg⟩ := hg
        have hk : s⁻¹ * g ∈ Z := by
          apply (hker _).mp
          rw [map_mul, map_inv, hsg, inv_mul_cancel]
        have hc : x * (s⁻¹ * g) = s⁻¹ * g * x :=
          Subgroup.mem_center_iff.mp hk x
        have he : g * x * g⁻¹ = s * x * s⁻¹ := by
          calc
            _ = s * (s⁻¹ * g * x) * g⁻¹ := by group
            _ = s * (x * (s⁻¹ * g)) * g⁻¹ := by rw [hc]
            _ = _ := by group
        rw [he]
        exact S.mul_mem (S.mul_mem hs hx) (S.inv_mem hs)
      · obtain ⟨K, hSK, hN, hK⟩ := hm (S.map f) e
        refine ⟨K.comap f, ?_, ⟨?_⟩, ?_⟩
        · intro x hx
          exact hSK (show f x ∈ S.map f from ⟨x, hx, rfl⟩)
        · intro x hx g
          change f (g * x * g⁻¹) ∈ K
          rw [map_mul, map_mul, map_inv]
          exact hN.conj_mem (f x) hx (f g)
        · intro he
          apply hK
          refine le_antisymm le_top ?_
          intro q _
          obtain ⟨x, rfl⟩ := fs q
          exact (show x ∈ K.comap f by rw [he]; exact Subgroup.mem_top _)

private theorem norm_commute {A : Type} [Group A] {p : ℕ}
    (hp : p = 2 ∨ p = 3) (x t : A) (ht : t ^ p = 1)
    (ha : (x * t) ^ p = 1) (hb : (x⁻¹ * t) ^ p = 1) :
    Commute x (t * x * t⁻¹) := by
  rcases hp with rfl | rfl
  · have he : x * (t * x * t⁻¹) = 1 := by
      calc
        _ = (x * t) ^ 2 * (t ^ 2)⁻¹ := by simp only [sq]; group
        _ = 1 := by rw [ha, ht, inv_one, one_mul]
    exact he.trans (mul_eq_one_comm.mp he).symm
  · change x * (t * x * t⁻¹) = t * x * t⁻¹ * x
    apply mul_inv_eq_one.mp
    let z := t ^ 2 * x * (t ^ 2)⁻¹
    calc
      _ = ((x * t) ^ 3 * (t ^ 3)⁻¹) * z⁻¹ * ((x⁻¹ * t) ^ 3 * (t ^ 3)⁻¹) * z := by
        simp only [z, pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by simp [ha, hb, ht]

private theorem small_prime
    {Ω : Type} [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)} [Finite G]
    {p : ℕ} (hp : p.Prime) (hs : p = 2 ∨ p = 3) (hG : IsPGroup p G)
    (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ w : Ω, g • w ≠ w) → orderOf g = p) : Monoid.exponent G = p := by
  classical
  obtain ⟨d, hd, hm⟩ := pgroup_filtration hp hG
  apply exponent_of_powers htr hfpf
  intro a
  induction a using (measure d).wf.induction
  rename_i x ih
  by_contra hx
  obtain ⟨w, hw⟩ : ∃ w : Ω, x • w = w := by
    by_contra h
    exact hx (by rw [← hfpf x (fun v hv => h ⟨v, hv⟩)]; exact pow_orderOf_eq_one x)
  let S := MulAction.stabilizer G w
  obtain ⟨b, hb⟩ := exists_derangement_of_transitive Ω G htr
  have hS : S ≠ ⊤ := fun e => hb w (show b ∈ S by rw [e]; exact Subgroup.mem_top _)
  obtain ⟨H, hSH, hN, hH⟩ := hm S hS
  have out (g : G) (hg : g ∉ H) : g ^ p = 1 := by
    suffices h : ∀ v : Ω, g • v ≠ v by rw [← hfpf g h]; exact pow_orderOf_eq_one g
    intro v hv
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G w v
    have hk : k⁻¹ * g * k ∈ S := by
      change (k⁻¹ * g * k) • w = w
      rw [mul_smul, mul_smul, hv, inv_smul_smul]
    exact hg (by simpa [mul_assoc] using hN.conj_mem _ (hSH hk) k)
  have xm : x ∈ H := hSH (show x ∈ S from hw)
  have c (t : G) (ht : t ∉ H) : x ^ p * t = t * x ^ p := by
    have no (y : G) (hy : y ∈ H) : y * t ∉ H :=
      fun e => ht (by simpa using H.mul_mem (H.inv_mem hy) e)
    have hc := norm_commute hs x t (out t ht) (out _ (no x xm)) (out _ (no _ (H.inv_mem xm)))
    have he := ih _ (hd x t (fun e => hx (by simp [e])))
    have hh : (t * x * t⁻¹) ^ p = t * x ^ p * t⁻¹ := by
      exact (map_pow (MulAut.conj t) x p).symm
    rw [hc.symm.inv_right.mul_pow, hh, inv_pow, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
    exact he.symm
  obtain ⟨u, _, hu⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hH)
  have allc (g : G) : x ^ p * g = g * x ^ p := by
    by_cases hg : g ∈ H
    · have h : u * g ∉ H := fun e => hu (by simpa using H.mul_mem e (H.inv_mem hg))
      apply mul_left_cancel (a := u)
      rw [← mul_assoc, ← c u hu, mul_assoc, c (u * g) h, mul_assoc]
    · exact c g hg
  apply hx
  apply Subtype.ext
  apply Equiv.ext
  intro v
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G w v
  change x ^ p • (g • w) = g • w
  have hw' : x ^ p • w = w := S.pow_mem (show x ∈ S from hw) p
  rw [← mul_smul, allc g, mul_smul, hw']

theorem kourovka_15_95.variants.p_eq_two
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (hG : IsPGroup 2 G) (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = 2) :
    Monoid.exponent G = 2 := by
  exact small_prime Nat.prime_two (Or.inl rfl) hG htr hfpf

theorem kourovka_15_95.variants.p_eq_three
    (Ω : Type) [Nontrivial Ω] (G : Subgroup (Equiv.Perm Ω))
    [Finite G] (hG : IsPGroup 3 G) (htr : MulAction.IsPretransitive G Ω)
    (hfpf : ∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = 3) :
    Monoid.exponent G = 3 := by
  exact small_prime Nat.prime_three (Or.inr rfl) hG htr hfpf

end Kourovka.«15.95»
