module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.IncreasingChains

/-!
# Overline Transform, Erratum 4 Counterexample, and Sharp $X$-Basis Repair

This module formalizes the second half of `DualSchubNote.tex:385–399` (`arXiv:2311.18099`,
*Dual Schubert polynomials via a Cauchy identity*), covering:

1. **Overline transform and outer LR identity**: `monomialScale`, `overlineX`
   ($\overline{x^\alpha} = \frac{|\alpha|!}{\alpha!} x^\alpha$), and
   `overlineX_skewDualSchubert_eq_sum_lrCoeff`.
2. **Erratum 4 (`\label{c:increasing}`, `DualSchubNote.tex:385–390`)**: at $u = 1$, $w = s_0 s_1$,
   and `<` on $\mathbb{N}_0$, $\overline{\mathfrak{D}_{1,w}}$ has $x_0 x_1$-coefficient $2$ and
   $x_1^2$-coefficient $-1/2$, refuting all three candidate literal interpretations of the middle
   expression (`overlineX_skewDualSchubert_counterexample`).
3. **Sharp $X$-basis repair**: `xDiffAlgHom_injective` establishes the isomorphism
   $\mathbb{Q}[X_0, X_1, \dots] \simeq \mathbb{Q}[x_0 - x_1, x_1 - x_2, \dots]$ via
   `xDiffAlgEquiv`; clearing each $X$-coordinate factorial $\alpha!$ (`clearAlphaFactXDiff`) gives
   `clearAlphaFactXDiff_skewDualSchubert_eq_sum_increasing`.

## Main declarations

* `monomialScale`, `coeff_monomialScale`, `monomialScale_monomial`.
* `overlineX`, `overlineX_monomial`, `overlineX_skewDualSchubert_eq_sum_lrCoeff`,
  `overlineX_skewDualSchubert_counterexample`.
* `xDiffAlgHom`, `xDiffAlgHom_injective`, `xDiffSubalgebra`, `xDiffAlgEquiv`,
  `skewDualSchubert_mem_xDiffSubalgebra`, `skewDualSchubertMem`, `clearAlphaFact`,
  `clearAlphaFactXDiff`, `clearAlphaFactXDiff_skewDualSchubert_eq_sum_increasing`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 3 (`DualSchubNote.tex:385–399`)

## Formalization Notes

* `\label{c:increasing}` (`DualSchubNote.tex:385–390`): `overlineX` scales $x$-monomials by
  $|\alpha|!/\alpha!$, whereas the middle expression uses $X_d = x_d - x_{d+1}$ and writes
  $1/\alpha!$ outside the sum over chains. At $u = 1$, $w = s_0 s_1$,
  `overlineX_skewDualSchubert_counterexample` refutes all three literal middle interpretations;
  acting in the $X$-basis via `xDiffAlgEquiv` and clearing $\alpha!$ (`clearAlphaFactXDiff`)
  yields `clearAlphaFactXDiff_skewDualSchubert_eq_sum_increasing`.
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section OverlineTransformAndErratumFour

/-- Linear operator scaling each monomial $x^\alpha$ by a weight $c(\alpha) \in A$. -/
noncomputable def monomialScale (A : Type*) [CommRing A] (c : (ℕ →₀ ℕ) → A) :
    MvPolynomial ℕ A →ₗ[A] MvPolynomial ℕ A where
  toFun p := ∑ α ∈ p.support, MvPolynomial.monomial α (c α * p.coeff α)
  map_add' p q := by
    classical
    have hite : ∀ (f : MvPolynomial ℕ A) (γ : ℕ →₀ ℕ),
        (if f.coeff γ ≠ 0 then c γ * f.coeff γ else 0) = c γ * f.coeff γ := fun f γ ↦ by
      split_ifs with h
      · rfl
      · rw [not_not.mp h, mul_zero]
    ext γ
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq, hite]
    split_ifs with h
    · linear_combination -c γ * h
    · ring
  map_smul' a p := by
    classical
    have hite : ∀ (f : MvPolynomial ℕ A) (γ : ℕ →₀ ℕ),
        (if f.coeff γ ≠ 0 then c γ * f.coeff γ else 0) = c γ * f.coeff γ := fun f γ ↦ by
      split_ifs with h
      · rfl
      · rw [not_not.mp h, mul_zero]
    ext γ
    simp only [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq, hite]
    split_ifs with h
    · linear_combination -c γ * h
    · ring

/-- Coefficient formula for `monomialScale`. -/
@[simp] theorem coeff_monomialScale (A : Type*) [CommRing A] (c : (ℕ →₀ ℕ) → A)
    (p : MvPolynomial ℕ A) (α : ℕ →₀ ℕ) :
    (monomialScale A c p).coeff α = c α * p.coeff α := by
  classical
  change (∑ β ∈ p.support, MvPolynomial.monomial β (c β * p.coeff β)).coeff α = c α * p.coeff α
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, mul_zero]

/-- Action of `monomialScale` on a single monomial. -/
@[simp] theorem monomialScale_monomial (A : Type*) [CommRing A] (c : (ℕ →₀ ℕ) → A)
    (α : ℕ →₀ ℕ) (a : A) :
    monomialScale A c (MvPolynomial.monomial α a) = MvPolynomial.monomial α (c α * a) := by
  classical
  ext β
  rw [coeff_monomialScale, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Hamaker's linear operator $\overline{\cdot}$ on the $x$-monomial basis
(`DualSchubNote.tex:385`): $\overline{x^\alpha} = \frac{|\alpha|!}{\alpha!} x^\alpha$. -/
noncomputable def overlineX (A : Type*) [CommRing A] [Algebra ℚ A] :
    MvPolynomial ℕ A →ₗ[A] MvPolynomial ℕ A :=
  monomialScale A fun α ↦
    algebraMap ℚ A ((α.degree.factorial : ℚ) / (MvPolynomial.multiFactorial α : ℚ))

/-- Action of `overlineX` on a single monomial $a x^\alpha$. -/
theorem overlineX_monomial (A : Type*) [CommRing A] [Algebra ℚ A]
    (α : ℕ →₀ ℕ) (a : A) :
    overlineX A (MvPolynomial.monomial α a) =
      MvPolynomial.monomial α
        (algebraMap ℚ A ((α.degree.factorial : ℚ) / (MvPolynomial.multiFactorial α : ℚ)) * a) :=
  monomialScale_monomial A _ α a

/-- The outer Littlewood–Richardson identity for `overlineX` (`DualSchubNote.tex:389`):
$\overline{\mathfrak{D}_{u,w}} = \sum_v c_{uv}^w \overline{\mathfrak{D}_{1,v}}$. -/
theorem overlineX_skewDualSchubert_eq_sum_lrCoeff (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) :
    overlineX A (skewDualSchubert A u w) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w • overlineX A (skewDualSchubert A 1 v) := by
  conv_lhs => rw [skewDualSchubert_eq_sum_lrCoeff A u w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul]

private lemma coxeterLength_eq_one_iff_local (v : SymmInf) :
    coxeterLength v = 1 → ∃ k : ℕ, v = simpleReflection k := by
  intro hv
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word v
  rw [hv] at hlen
  rcases L with _ | ⟨k, _ | _⟩
  · simp at hlen
  · exact ⟨k, by simpa [wordProd_cons, wordProd_nil] using hprod.symm⟩
  · simp at hlen

private lemma KBruhatCover_sr_mul_sr_iff (d : ℕ) (v : SymmInf) :
    KBruhatCover d v (simpleReflection 0 * simpleReflection 1) ↔
      (v = simpleReflection 0 ∧ d = 1) ∨
      (v = simpleReflection 1 ∧ (d = 0 ∨ d = 1)) := by
  constructor
  · intro h
    obtain ⟨a, b, hak, hkb, heq, hlen⟩ := (kBruhatCover_def d v _).mp h
    have hlen_w : coxeterLength (simpleReflection 0 * simpleReflection 1) = 2 :=
      coxeterLength_sr_mul_sr (by omega)
    have hlen_v : coxeterLength v = 1 := by omega
    have hw_mem : simpleReflection 0 * simpleReflection 1 ∈ symmSubgroup 3 :=
      mul_mem ((simpleReflection_mem_symmSubgroup_iff 0 3).mpr (by omega))
        ((simpleReflection_mem_symmSubgroup_iff 1 3).mpr (by omega))
    obtain ⟨⟨a', b', hab', hb3, heq'⟩, _⟩ := h.bruhatCover.lt_and_mem_symmSubgroup hw_mem
    obtain ⟨rfl, rfl⟩ := BruhatCover.unique_swap (by omega) hab' (heq.symm.trans heq')
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · have hv_eq : v = simpleReflection 0 * simpleReflection 1 * swapPerm 0 1 := by
        rw [heq, mul_assoc, swapPerm_mul_self, mul_one]
      have hv_val : v = swapPerm 0 2 := by
        rw [hv_eq]
        ext i
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def, h0, h1, h2]
      obtain ⟨k, hk⟩ := coxeterLength_eq_one_iff_local v hlen_v
      rw [hv_val] at hk
      have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [coe_swapPerm, coe_simpleReflection] at h0
      · simp [coe_swapPerm, coe_simpleReflection, Equiv.swap_apply_def,
          show 0 ≠ k by exact Ne.symm hk0] at h0
    · have hv_eq : v = simpleReflection 0 * simpleReflection 1 * swapPerm 0 2 := by
        rw [heq, mul_assoc, swapPerm_mul_self, mul_one]
      have hv_val : simpleReflection 0 * simpleReflection 1 * swapPerm 0 2 =
          simpleReflection 1 := by
        ext i
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def, h0, h1, h2]
      exact Or.inr ⟨hv_eq.trans hv_val, by omega⟩
    · exact absurd hkb (by omega)
    · have hv_eq : v = simpleReflection 0 * simpleReflection 1 * swapPerm 1 2 := by
        rw [heq, mul_assoc, swapPerm_mul_self, mul_one]
      have hv_val : simpleReflection 0 * simpleReflection 1 * swapPerm 1 2 =
          simpleReflection 0 := by
        ext i; simp [simpleReflection_def, mul_assoc]
      exact Or.inl ⟨hv_eq.trans hv_val, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hd⟩)
    · exact (kBruhatCover_def _ _ _).mpr ⟨1, 2, le_rfl, Nat.lt_succ_self 1, rfl, by
        rw [coxeterLength_sr_mul_sr (by omega), coxeterLength_simpleReflection]⟩
    · have heq : simpleReflection 0 * simpleReflection 1 =
          simpleReflection 1 * swapPerm 0 2 := by
        ext i
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def]
        · have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 2 := by omega
          simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
            Equiv.swap_apply_def, h0, h1, h2]
      exact (kBruhatCover_def _ _ _).mpr ⟨0, 2, Nat.zero_le d, by omega, heq, by
        rw [coxeterLength_sr_mul_sr (by omega), coxeterLength_simpleReflection]⟩

private lemma labeledChainCount_one_s0s1 (d : List ℕ) :
    labeledChainCount d 1 (simpleReflection 0 * simpleReflection 1) =
      if d = [0, 1] ∨ d = [1, 0] ∨ d = [1, 1] then 1 else 0 := by
  classical
  by_cases hlen : d.length = 2
  · rcases d with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [labeledChainCount_cons, kBruhatCovers_one, Finset.sum_singleton, labeledChainCount_cons]
      have hsr_inj : Function.Injective simpleReflection := fun x y h ↦ by
        by_contra hne
        have hx := congrArg (fun z : SymmInf ↦ (z : Equiv.Perm ℕ) x) h
        simp only [coe_simpleReflection, Equiv.swap_apply_def] at hx
        split_ifs at hx <;> omega
      by_cases hc : KBruhatCover b (simpleReflection a)
          (simpleReflection 0 * simpleReflection 1)
      · rw [Finset.sum_eq_single (simpleReflection 0 * simpleReflection 1)]
        · rw [labeledChainCount_nil, ite_eq_left rfl]
          have hmem := (KBruhatCover_sr_mul_sr_iff b (simpleReflection a)).mp hc
          have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 0 ∨ b = 1)) := by
            rcases hmem with ⟨h0, h1⟩ | ⟨h1, hb⟩
            · exact Or.inl ⟨hsr_inj h0, h1⟩
            · exact Or.inr ⟨hsr_inj h1, hb⟩
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
        · intro v _ hv
          rw [labeledChainCount_nil, ite_eq_right hv]
        · intro hnot
          exact absurd (mem_kBruhatCovers_iff.mpr hc) hnot
      · rw [Finset.sum_eq_zero]
        · have hcases : ¬ ([a, b] = [0, 1] ∨ [a, b] = [1, 0] ∨ [a, b] = [1, 1]) := by
            rintro (h | h | h) <;> simp only [List.cons.injEq, and_true] at h <;>
              rcases h with ⟨rfl, rfl⟩ <;> apply hc <;> rw [KBruhatCover_sr_mul_sr_iff] <;> simp
          rw [ite_eq_right hcases]
        · intro v hv
          rw [labeledChainCount_nil]
          have hne : v ≠ simpleReflection 0 * simpleReflection 1 := fun heq ↦ by
            subst heq
            exact hc (mem_kBruhatCovers_iff.mp hv)
          rw [ite_eq_right hne]
    · simp only [List.length_cons] at hlen; omega
  · have h0 : labeledChainCount d 1 (simpleReflection 0 * simpleReflection 1) = 0 := by
      by_contra hne
      have := coxeterLength_eq_of_labeledChainCount_ne_zero hne
      rw [coxeterLength_one, coxeterLength_sr_mul_sr (by omega)] at this
      omega
    have hnot : ¬ (d = [0, 1] ∨ d = [1, 0] ∨ d = [1, 1]) := by
      rintro (rfl | rfl | rfl) <;> simp at hlen
    rw [h0, ite_eq_right hnot]

private lemma X_mul_X_eq_monomial (i j : ℕ) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ℕ ℚ) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [← pow_one (MvPolynomial.X i : MvPolynomial ℕ ℚ),
    ← pow_one (MvPolynomial.X j : MvPolynomial ℕ ℚ),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- **Erratum 4 counterexample** (`DualSchubNote.tex:385–390`):
at $u = 1$, $w = s_0 s_1$, and `<` on $\mathbb{N}_0$, $\overline{\mathfrak{D}_{1,w}}$
differs from all three candidate literal middle expressions of `\label{c:increasing}`:
`(1)` $\sum_{C \in \mathcal{C}_<(1,w)} \frac{1}{\alpha(C)!} \prod X_{d_i}$ (differs at $x_0 x_1$),
`(2)` $\sum_{C \in \mathcal{C}_<(1,w)} \prod X_{d_i}$ (differs at $x_0 x_1$ and $x_1^2$), and
`(3)` $\sum_{C \in \mathcal{C}_<(1,w)} \frac{p!}{\alpha(C)!} \prod X_{d_i}$ (differs at $x_1^2$). -/
theorem overlineX_skewDualSchubert_counterexample :
    let w := simpleReflection 0 * simpleReflection 1
    let lhs := overlineX ℚ (skewDualSchubert ℚ 1 w)
    let rhsDivAlpha := ∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
      (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
        (C.1.labels.map (xDiff ℚ)).prod
    let rhsUnscaled := ∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
      (C.1.labels.map (xDiff ℚ)).prod
    let rhsFactorialDivAlpha := ∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
      (((coxeterLength w - coxeterLength 1).factorial : ℚ) /
        (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
        (C.1.labels.map (xDiff ℚ)).prod
    lhs ≠ rhsDivAlpha ∧ lhs ≠ rhsUnscaled ∧ lhs ≠ rhsFactorialDivAlpha := by
  classical
  set w := simpleReflection 0 * simpleReflection 1
  have hw_mem : w ∈ symmSubgroup 3 :=
    mul_mem ((simpleReflection_mem_symmSubgroup_iff 0 3).mpr (by omega))
      ((simpleReflection_mem_symmSubgroup_iff 1 3).mpr (by omega))
  have hlen : coxeterLength w - coxeterLength 1 = 2 := by
    rw [coxeterLength_one, coxeterLength_sr_mul_sr (by omega)]
  have hskew : skewDualSchubert ℚ 1 w =
      xDiff ℚ 0 * xDiff ℚ 1 + (1 / 2 : ℚ) • (xDiff ℚ 1 * xDiff ℚ 1) := by
    rw [skewDualSchubert_eq_sum_labeledChainCount ℚ 1 w 3 hw_mem, hlen]
    let B := (finite_lists_of_bounded 3 2).toFinset
    have hmem01 : [0, 1] ∈ B :=
      (finite_lists_of_bounded 3 2).mem_toFinset.mpr ⟨rfl, fun r hr ↦ by simp at hr; omega⟩
    have hmem10 : [1, 0] ∈ B :=
      (finite_lists_of_bounded 3 2).mem_toFinset.mpr ⟨rfl, fun r hr ↦ by simp at hr; omega⟩
    have hmem11 : [1, 1] ∈ B :=
      (finite_lists_of_bounded 3 2).mem_toFinset.mpr ⟨rfl, fun r hr ↦ by simp at hr; omega⟩
    have hsub : ({[0, 1], [1, 0], [1, 1]} : Finset (List ℕ)) ⊆ B := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub fun d _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [labeledChainCount_one_s0s1, ite_eq_right (by tauto), Nat.cast_zero, zero_smul]]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hc01 : labeledChainCount [0, 1] 1 w = 1 := by
      rw [labeledChainCount_one_s0s1]; exact ite_eq_left (Or.inl rfl)
    have hc10 : labeledChainCount [1, 0] 1 w = 1 := by
      rw [labeledChainCount_one_s0s1]; exact ite_eq_left (Or.inr (Or.inl rfl))
    have hc11 : labeledChainCount [1, 1] 1 w = 1 := by
      rw [labeledChainCount_one_s0s1]; exact ite_eq_left (Or.inr (Or.inr rfl))
    have hrat : ∀ q : ℚ, algebraMap ℚ ℚ q = q := fun _ ↦ rfl
    rw [hc01, hc10, hc11]
    simp only [hrat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_one, one_smul, Nat.factorial_two, Nat.cast_ofNat, smul_add]
    rw [mul_comm (xDiff ℚ 1) (xDiff ℚ 0)]
    module
  have hskew_poly : skewDualSchubert ℚ 1 w =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 -
        (1 / 2 : ℚ) • (MvPolynomial.X 1 * MvPolynomial.X 1) +
        (1 / 2 : ℚ) • (MvPolynomial.X 2 * MvPolynomial.X 2) := by
    rw [hskew, xDiff_def, xDiff_def]
    simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl]
    have h2 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ℕ ℚ) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C (R := ℚ)) 2, ← map_mul]; norm_num
    linear_combination (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2) * h2
  let α01 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let α02 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let α11 : ℕ →₀ ℕ := Finsupp.single 1 2
  let α22 : ℕ →₀ ℕ := Finsupp.single 2 2
  have hskew_mon : skewDualSchubert ℚ 1 w =
      MvPolynomial.monomial α01 (1 : ℚ) - MvPolynomial.monomial α02 1 -
        MvPolynomial.monomial α11 (1 / 2) + MvPolynomial.monomial α22 (1 / 2) := by
    rw [hskew_poly, X_mul_X_eq_monomial 0 1, X_mul_X_eq_monomial 0 2]
    have hX11 : (1 / 2 : ℚ) • (MvPolynomial.X 1 * MvPolynomial.X 1 : MvPolynomial ℕ ℚ) =
        MvPolynomial.monomial α11 (1 / 2) := by
      rw [← pow_two, MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
    have hX22 : (1 / 2 : ℚ) • (MvPolynomial.X 2 * MvPolynomial.X 2 : MvPolynomial ℕ ℚ) =
        MvPolynomial.monomial α22 (1 / 2) := by
      rw [← pow_two, MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
    rw [hX11, hX22]
  have hα01_deg : α01.degree = 2 := by simp [α01, Finsupp.degree_single]
  have hα01_mf : MvPolynomial.multiFactorial α01 = 1 := by
    rw [show α01 = Finsupp.single 0 1 + Finsupp.single 1 1 from rfl,
      MvPolynomial.multiFactorial_add_single]
    simp [MvPolynomial.multiFactorial_single]
  have hα11_deg : α11.degree = 2 := by simp [α11, Finsupp.degree_single]
  have hα11_mf : MvPolynomial.multiFactorial α11 = 2 := by
    simp [α11, MvPolynomial.multiFactorial_single]
  have h01_02 : α01 ≠ α02 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp [α01, α02] at this
  have h01_11 : α01 ≠ α11 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [α01, α11] at this
  have h01_22 : α01 ≠ α22 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [α01, α22] at this
  have h11_02 : α11 ≠ α02 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [α02, α11] at this
  have h11_22 : α11 ≠ α22 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp [α11, α22] at this
  have hrat : ∀ q : ℚ, algebraMap ℚ ℚ q = q := fun _ ↦ rfl
  have hcoeff_lhs_01 : (overlineX ℚ (skewDualSchubert ℚ 1 w)).coeff α01 = 2 := by
    rw [overlineX, coeff_monomialScale, hrat, hα01_deg, hα01_mf, hskew_mon]
    simp [MvPolynomial.coeff_monomial, h01_02.symm, h01_11.symm, h01_22.symm]
  have hcoeff_lhs_11 : (overlineX ℚ (skewDualSchubert ℚ 1 w)).coeff α11 = -1 / 2 := by
    rw [overlineX, coeff_monomialScale, hrat, hα11_deg, hα11_mf, hskew_mon]
    simp [MvPolynomial.coeff_monomial, h01_11, h11_02.symm, h11_22.symm]
    norm_num
  have hsum_gen : ∀ (F : List ℕ → MvPolynomial ℕ ℚ),
      (∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels}, F C.1.labels) =
        F [0, 1] + F [1, 1] := fun F ↦ by
    let B := (finite_lists_of_bounded 3 2).toFinset.filter fun d ↦ IsOrdIncreasing (· < ·) d
    have hmem01 : [0, 1] ∈ B := Finset.mem_filter.mpr
      ⟨(finite_lists_of_bounded 3 2).mem_toFinset.mpr ⟨rfl, fun r hr ↦ by simp at hr; omega⟩,
        (isOrdIncreasing_def _ _).mpr (by simp)⟩
    have hmem11 : [1, 1] ∈ B := Finset.mem_filter.mpr
      ⟨(finite_lists_of_bounded 3 2).mem_toFinset.mpr ⟨rfl, fun r hr ↦ by simp at hr; omega⟩,
        (isOrdIncreasing_def _ _).mpr (by simp)⟩
    let e : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels} ≃
        Σ d : ↥B, {C : LabeledChain 1 w // C.labels = d.1} :=
      { toFun := fun ⟨C, hC⟩ ↦
          ⟨⟨C.labels, Finset.mem_filter.mpr
            ⟨(finite_lists_of_bounded 3 2).mem_toFinset.mpr
              ⟨by rw [C.labels_length, hlen], C.mem_labels_lt hw_mem⟩, hC⟩⟩, ⟨C, rfl⟩⟩
        invFun := fun ⟨d, ⟨C, hC⟩⟩ ↦ ⟨C, hC.symm ▸ (Finset.mem_filter.mp d.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨d, ⟨C, hC⟩⟩ ↦ by
          have hpair : ∀ {a₁ a₂ : ↥B} (ha : a₁ = a₂)
              {C₁ : {C' : LabeledChain 1 w // C'.labels = a₁.1}}
              {C₂ : {C' : LabeledChain 1 w // C'.labels = a₂.1}},
              C₁.1 = C₂.1 →
              (⟨a₁, C₁⟩ : Σ a : ↥B, {C' : LabeledChain 1 w // C'.labels = a.1}) = ⟨a₂, C₂⟩ := by
            rintro a₁ a₂ rfl C₁ C₂ hCeq
            have : C₁ = C₂ := Subtype.ext hCeq
            subst this; rfl
          exact hpair (Subtype.ext hC) rfl }
    rw [Fintype.sum_equiv e (fun C ↦ F C.1.labels) (fun q ↦ F q.1.1) fun _ ↦ rfl,
      Fintype.sum_sigma]
    have hterm : ∀ d : ↥B,
        (∑ _ : {C : LabeledChain 1 w // C.labels = d.1}, F d.1) =
          labeledChainCount d.1 1 w • F d.1 := fun d ↦ by
      rw [Finset.sum_const, Finset.card_univ, card_labeledChain_eq_labeledChainCount]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort B (fun d ↦ labeledChainCount d 1 w • F d),
      ← Finset.sum_subset (show ({[0, 1], [1, 1]} : Finset (List ℕ)) ⊆ B by
        intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption) fun d hdB hnot ↦ by
      have hinc : IsOrdIncreasing (· < ·) d := (Finset.mem_filter.mp hdB).2
      have hd10 : d ≠ [1, 0] := fun h ↦ by
        rw [h, isOrdIncreasing_def] at hinc; simp at hinc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [labeledChainCount_one_s0s1, ite_eq_right (by tauto), zero_smul]]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    have hc01 : labeledChainCount [0, 1] 1 w = 1 := by
      rw [labeledChainCount_one_s0s1]; exact ite_eq_left (Or.inl rfl)
    have hc11 : labeledChainCount [1, 1] 1 w = 1 := by
      rw [labeledChainCount_one_s0s1]; exact ite_eq_left (Or.inr (Or.inr rfl))
    rw [hc01, hc11, one_smul, one_smul]
  have hm01 : MvPolynomial.multiFactorial (listContent [0, 1]) = 1 := by
    rw [show listContent [0, 1] = α01 by
      rw [listContent_cons, listContent_cons, listContent_nil, zero_add, add_comm]]
    exact hα01_mf
  have hm11 : MvPolynomial.multiFactorial (listContent [1, 1]) = 2 := by
    rw [show listContent [1, 1] = α11 by
      rw [listContent_cons, listContent_cons, listContent_nil, zero_add, ← Finsupp.single_add]]
    exact hα11_mf
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun p : MvPolynomial ℕ ℚ ↦ p.coeff α01) heq
    have hcalc : (∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
        (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
          (C.1.labels.map (xDiff ℚ)).prod) =
        xDiff ℚ 0 * xDiff ℚ 1 + (1 / 2 : ℚ) • (xDiff ℚ 1 * xDiff ℚ 1) := by
      rw [hsum_gen (fun d ↦ (1 / (MvPolynomial.multiFactorial (listContent d) : ℚ)) •
        (d.map (xDiff ℚ)).prod), hm01, hm11]
      simp
    rw [hcoeff_lhs_01, hcalc, ← hskew, hskew_mon] at h1
    simp [MvPolynomial.coeff_monomial, h01_02.symm, h01_11.symm, h01_22.symm] at h1
  · intro heq
    have h1 := congrArg (fun p : MvPolynomial ℕ ℚ ↦ p.coeff α01) heq
    have hcalc : (∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
        (C.1.labels.map (xDiff ℚ)).prod) =
        MvPolynomial.monomial α01 (1 : ℚ) - MvPolynomial.monomial α02 1 -
          (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 2 * MvPolynomial.X 2) := by
      rw [hsum_gen (fun d ↦ (d.map (xDiff ℚ)).prod)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, xDiff_def]
      rw [← X_mul_X_eq_monomial 0 1, ← X_mul_X_eq_monomial 0 2]
      ring
    rw [hcalc, hcoeff_lhs_01] at h1
    have hX12 : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial ℕ ℚ).coeff α01 = 0 := by
      have hne : (Finsupp.single 1 1 + Finsupp.single 2 1 : ℕ →₀ ℕ) ≠ α01 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [α01] at this
      rw [X_mul_X_eq_monomial 1 2, MvPolynomial.coeff_monomial, ite_eq_right hne]
    have hX22 : (MvPolynomial.X 2 * MvPolynomial.X 2 : MvPolynomial ℕ ℚ).coeff α01 = 0 := by
      have hne : (Finsupp.single 2 1 + Finsupp.single 2 1 : ℕ →₀ ℕ) ≠ α01 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [α01] at this
      rw [X_mul_X_eq_monomial 2 2, MvPolynomial.coeff_monomial, ite_eq_right hne]
    simp [MvPolynomial.coeff_monomial, h01_02.symm, hX12, hX22] at h1
  · intro heq
    have h1 := congrArg (fun p : MvPolynomial ℕ ℚ ↦ p.coeff α11) heq
    have hcalc : (∑ C : {C : LabeledChain 1 w // IsOrdIncreasing (· < ·) C.labels},
        (((coxeterLength w - coxeterLength 1).factorial : ℚ) /
          (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
          (C.1.labels.map (xDiff ℚ)).prod) =
        MvPolynomial.monomial α01 (2 : ℚ) - MvPolynomial.monomial α02 2 -
          MvPolynomial.monomial α11 1 + MvPolynomial.monomial α22 1 := by
      rw [hsum_gen (fun d ↦ (((coxeterLength w - coxeterLength 1).factorial : ℚ) /
        (MvPolynomial.multiFactorial (listContent d) : ℚ)) • (d.map (xDiff ℚ)).prod), hlen,
        hm01, hm11]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Nat.factorial_two, Nat.cast_ofNat, Nat.cast_one, div_one,
        div_self (by norm_num : (2 : ℚ) ≠ 0), xDiff_def, Algebra.smul_def,
        MvPolynomial.algebraMap_eq]
      have hX11 : (MvPolynomial.X 1 * MvPolynomial.X 1 : MvPolynomial ℕ ℚ) =
          MvPolynomial.monomial α11 1 := by
        rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
      have hX22 : (MvPolynomial.X 2 * MvPolynomial.X 2 : MvPolynomial ℕ ℚ) =
          MvPolynomial.monomial α22 1 := by
        rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
      have h2_01 : MvPolynomial.monomial α01 (2 : ℚ) =
          MvPolynomial.C 2 * MvPolynomial.monomial α01 1 := by
        simp [MvPolynomial.C_mul_monomial]
      have h2_02 : MvPolynomial.monomial α02 (2 : ℚ) =
          MvPolynomial.C 2 * MvPolynomial.monomial α02 1 := by
        simp [MvPolynomial.C_mul_monomial]
      rw [h2_01, h2_02, ← X_mul_X_eq_monomial 0 1, ← X_mul_X_eq_monomial 0 2, ← hX11, ← hX22]
      rw [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl, map_one,
        show (MvPolynomial.C (2 : ℚ) : MvPolynomial ℕ ℚ) = 2 from map_ofNat _ 2]
      ring
    rw [hcalc, hcoeff_lhs_11] at h1
    simp [MvPolynomial.coeff_monomial, h01_11, h11_02.symm, h11_22.symm] at h1
    norm_num at h1

end OverlineTransformAndErratumFour

section SharpXBasisRepair

/-- Evaluation algebra homomorphism substituting $t_d \mapsto X_d = x_d - x_{d+1}$. -/
noncomputable def xDiffAlgHom (A : Type*) [CommRing A] :
    MvPolynomial ℕ A →ₐ[A] MvPolynomial ℕ A :=
  MvPolynomial.aeval (xDiff A)

/-- Injectivity of `xDiffAlgHom A`: the root differences $X_0, X_1, \dots$ are algebraically
independent over `A`. -/
theorem xDiffAlgHom_injective (A : Type*) [CommRing A] :
    Function.Injective (xDiffAlgHom A) := by
  intro P Q hPQ
  let N : ℕ := (P.vars ∪ Q.vars).sup id + 1
  let ψ : MvPolynomial ℕ A →ₐ[A] MvPolynomial ℕ A :=
    MvPolynomial.aeval fun k ↦ if k < N then ∑ j ∈ Finset.Ico k N, MvPolynomial.X j else 0
  have hψ_xDiff : ∀ d < N, ψ (xDiff A d) = MvPolynomial.X d := fun d hd ↦ by
    rw [xDiff_def, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_left hd,
      Finset.sum_eq_sum_Ico_succ_bot hd]
    by_cases hd1 : d + 1 < N
    · rw [ite_eq_left hd1, add_sub_cancel_right]
    · have hd_eq : d + 1 = N := by omega
      rw [ite_eq_right hd1, hd_eq, Finset.Ico_self, Finset.sum_empty, add_zero, sub_zero]
  have hcomp : ∀ R : MvPolynomial ℕ A, (∀ d ∈ R.vars, d < N) →
      ψ (xDiffAlgHom A R) = R := fun R hR ↦
    MvPolynomial.hom_congr_vars
      (f₁ := (ψ.comp (xDiffAlgHom A)).toRingHom) (f₂ := RingHom.id (MvPolynomial ℕ A))
      (by ext a; simp)
      (fun d hd _ ↦ by simpa [xDiffAlgHom] using hψ_xDiff d (hR d hd))
      rfl
  have hP_vars : ∀ d ∈ P.vars, d < N := fun d hd ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hd))
  have hQ_vars : ∀ d ∈ Q.vars, d < N := fun d hd ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hd))
  rw [← hcomp P hP_vars, ← hcomp Q hQ_vars, hPQ]

/-- Subalgebra `A[x_0 - x_1, x_1 - x_2, ...]` generated by root differences `xDiff A d`. -/
noncomputable abbrev xDiffSubalgebra (A : Type*) [CommRing A] : Subalgebra A (MvPolynomial ℕ A) :=
  (xDiffAlgHom A).range

/-- Canonical $A$-algebra isomorphism
$A[X_0, X_1, \dots] \simeq_A A[x_0 - x_1, x_1 - x_2, \dots]$. -/
noncomputable def xDiffAlgEquiv (A : Type*) [CommRing A] :
    MvPolynomial ℕ A ≃ₐ[A] xDiffSubalgebra A :=
  AlgEquiv.ofInjective (xDiffAlgHom A) (xDiffAlgHom_injective A)

/-- Every `skewDualSchubert A u w` lies in `xDiffSubalgebra A`. -/
theorem skewDualSchubert_mem_xDiffSubalgebra (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) : skewDualSchubert A u w ∈ xDiffSubalgebra A := by
  rw [skewDualSchubert_eq_labeledChain_sum]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun C _ ↦ ?_) _
  refine Subalgebra.list_prod_mem _ fun y hy ↦ ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
  exact ⟨MvPolynomial.X d, by simp [xDiffAlgHom]⟩

/-- `skewDualSchubert A u w` viewed inside `xDiffSubalgebra A`. -/
noncomputable def skewDualSchubertMem (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) : xDiffSubalgebra A :=
  ⟨skewDualSchubert A u w, skewDualSchubert_mem_xDiffSubalgebra A u w⟩

/-- $X$-coordinate scaling map $X^\alpha \mapsto \alpha! X^\alpha$. -/
noncomputable def clearAlphaFact (A : Type*) [CommRing A] :
    MvPolynomial ℕ A →ₗ[A] MvPolynomial ℕ A :=
  monomialScale A fun α ↦ (MvPolynomial.multiFactorial α : A)

/-- Conjugated linear map on `xDiffSubalgebra A` multiplying each $X$-basis monomial
$X^\alpha = \prod X_i^{\alpha_i}$ by $\alpha!$. -/
noncomputable def clearAlphaFactXDiff (A : Type*) [CommRing A] :
    xDiffSubalgebra A →ₗ[A] xDiffSubalgebra A :=
  (xDiffAlgEquiv A).toLinearEquiv.toLinearMap.comp
    ((clearAlphaFact A).comp (xDiffAlgEquiv A).symm.toLinearEquiv.toLinearMap)

/-- **Sharp $X$-basis repair of `\label{c:increasing}`**: acting on the root-difference
subalgebra `xDiffSubalgebra A` via `clearAlphaFactXDiff A`, clearing each $\alpha(C)!$ yields the
unweighted $\prec$-increasing chain sum and matches its Littlewood–Richardson expansion:
$\widetilde{\mathfrak{D}_{u,w}} = \sum_{C \in \mathcal{C}_\prec(u,w)} \prod_i X_{d_i}
= \sum_v c_{uv}^w \widetilde{\mathfrak{D}_{1,v}}$. -/
theorem clearAlphaFactXDiff_skewDualSchubert_eq_sum_increasing (A : Type*) [CommRing A]
    [Algebra ℚ A] (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (u w : SymmInf) :
    (clearAlphaFactXDiff A (skewDualSchubertMem A u w) : MvPolynomial ℕ A) =
      ∑ C : {C : LabeledChain u w // IsOrdIncreasing lt C.labels},
        (C.1.labels.map (xDiff A)).prod ∧
    (clearAlphaFactXDiff A (skewDualSchubertMem A u w) : MvPolynomial ℕ A) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w •
          (clearAlphaFactXDiff A (skewDualSchubertMem A 1 v) : MvPolynomial ℕ A) := by
  have hpre : ∀ a b : SymmInf,
      (xDiffAlgEquiv A).symm (skewDualSchubertMem A a b) =
        ∑ C : {C : LabeledChain a b // IsOrdIncreasing lt C.labels},
          algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
            MvPolynomial.monomial (listContent C.1.labels) 1 := fun a b ↦ by
    refine (xDiffAlgEquiv A).injective ?_
    rw [(xDiffAlgEquiv A).apply_symm_apply]
    refine Subtype.ext ?_
    change skewDualSchubert A a b = (xDiffSubalgebra A).val (xDiffAlgEquiv A _)
    rw [skewDualSchubert_eq_sum_increasing A lt a b, map_sum, map_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [map_smul]
    congr 1
    symm
    change xDiffAlgHom A (MvPolynomial.monomial (listContent C.1.labels) 1) = _
    rw [← prod_map_X_eq_monomial_listContent A C.1.labels, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ ↦ by simp [xDiffAlgHom]
  have hclear : ∀ a b : SymmInf,
      (clearAlphaFactXDiff A (skewDualSchubertMem A a b) : MvPolynomial ℕ A) =
        ∑ C : {C : LabeledChain a b // IsOrdIncreasing lt C.labels},
          (C.1.labels.map (xDiff A)).prod := fun a b ↦ by
    change (xDiffSubalgebra A).val (xDiffAlgEquiv A (clearAlphaFact A
      ((xDiffAlgEquiv A).symm (skewDualSchubertMem A a b)))) = _
    rw [hpre a b, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [map_smul, clearAlphaFact, monomialScale_monomial, mul_one]
    have hmf_cancel : (MvPolynomial.multiFactorial (listContent C.1.labels) : A) *
        algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul]
      have hne : (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero _)
      rw [mul_one_div_cancel hne, map_one]
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_comm (algebraMap ℚ A _), hmf_cancel]
    change xDiffAlgHom A (MvPolynomial.monomial (listContent C.1.labels) 1) = _
    rw [← prod_map_X_eq_monomial_listContent A C.1.labels, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ ↦ by simp [xDiffAlgHom]
  refine ⟨hclear u w, ?_⟩
  have hmem_lr : skewDualSchubertMem A u w =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w • skewDualSchubertMem A 1 v := by
    apply Subtype.ext
    simpa [skewDualSchubertMem] using skewDualSchubert_eq_sum_lrCoeff A u w
  change (xDiffSubalgebra A).val (clearAlphaFactXDiff A (skewDualSchubertMem A u w)) = _
  rw [hmem_lr, map_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, Subalgebra.val_apply, SetLike.val_smul]

end SharpXBasisRepair

end Papers.arxiv_2311_18099
