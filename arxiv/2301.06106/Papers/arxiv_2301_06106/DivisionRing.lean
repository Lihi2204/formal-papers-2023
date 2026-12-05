module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Papers.arxiv_2301_06106.Defs
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Nilpotent Jordan Normal Form and Rank over Division Rings

This module establishes the existence of a Jordan-chain basis for any nilpotent endomorphism of a
finite-dimensional vector space over an arbitrary division ring `K`, and derives the nilpotent
Jordan normal form and exact division-ring rank formula for nilpotent square matrices over a
division ring `D`. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.exists_jordanChainBasis_of_divisionRing`: every nilpotent
  endomorphism of a finite-dimensional vector space over a division ring admits a finite
  `Module.End.JordanChainBasis`.
* `Papers.arxiv_2301_06106.isNilpotent_iff_exists_jordanChainBasis_of_divisionRing`: an
  endomorphism of a finite-dimensional vector space over a division ring is nilpotent if and only
  if it admits a finite `Module.End.JordanChainBasis`.
* `Papers.arxiv_2301_06106.divRingRank_eq_of_isSimilar`: similar matrices over a division ring
  have equal `Matrix.divRingRank`.
* `Papers.arxiv_2301_06106.exists_isSimilar_sigmaBlockDiag_singleJordanZero_of_divisionRing`:
  every nilpotent matrix `A : Matrix (Fin n) (Fin n) D` over a division ring is similar to a
  block-diagonal direct sum of lower nilpotent Jordan blocks `singleJordanAndZeros (r i) 0` of
  positive sizes summing to `n`, with `A.divRingRank = ∑ i, (r i - 1)`.

## Source correspondence

* Section 3, Remark 3.15 (`main.tex:807-809`): reduction of an arbitrary nilpotent matrix over a
  division ring `D` to its nilpotent Jordan canonical form with exact rank count.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open Module Submodule Finset
open scoped Matrix

/-! ### Jordan-chain basis over a division ring -/

section DivisionRingJordanChain

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {f : Module.End K V}

/-- If `f ^ m` kills `v`, then `f ^ k` kills `v` for all `m ≤ k`. -/
private theorem pow_apply_eq_zero_of_le {m k : ℕ} {v : V} (hmk : m ≤ k) (hv : (f ^ m) v = 0) :
    (f ^ k) v = 0 := by
  have hk : k = (k - m) + m := by omega
  rw [hk, pow_add, _root_.mul_apply_eq_comp, hv, map_zero]

/-- If `f ^ m` kills `v` and the linear functional `φ` does not vanish at `(f ^ (m - 1)) v`, then
the vectors `j ↦ φ ((f ^ j) ((f ^ i) v))` in `Fin m → K` for `i : Fin m` are linearly
independent over the division ring `K`. -/
private theorem linearIndependent_dual_pow_apply_divRing {m : ℕ} {v : V} (φ : Module.Dual K V)
    (hv : (f ^ m) v = 0) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K
      (fun i : Fin m ↦ fun j : Fin m ↦ φ ((f ^ (j : ℕ)) ((f ^ (i : ℕ)) v))) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  suffices ∀ t, ∀ i : Fin m, (i : ℕ) = t → a i = 0 from fun i ↦ this i i rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro i rfl
    have hsum := congrFun ha ⟨m - 1 - i, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · rw [← _root_.mul_apply_eq_comp, ← pow_add, show m - 1 - i + i = m - 1 by omega] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hφ
    · intro i' _ hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with hlt | hgt
      · rw [ih i' hlt i' rfl, zero_mul]
      · rw [← _root_.mul_apply_eq_comp, ← pow_add, pow_apply_eq_zero_of_le (by omega) hv,
          map_zero, mul_zero]
    · simp

/-- Linearly independent Jordan chains for `f` spanning an invariant submodule `Z`. -/
private structure DivRingJordanChains (f : Module.End K V) (Z : Submodule K V) (ι : Type*) where
  len : ι → ℕ
  head : ι → V
  len_pos (i : ι) : 0 < len i
  pow_len_apply_head (i : ι) : (f ^ len i) (head i) = 0
  linearIndependent :
    LinearIndependent K (fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1))
  span_eq :
    span K (Set.range (fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1))) = Z

/-- Appending one Jordan chain of length `m` and head `v` to existing Jordan chains spanning a
disjoint submodule `Z`. -/
private theorem exists_divRingJordanChains_sup {m : ℕ} {v : V} (hm : 0 < m)
    (hv : (f ^ m) v = 0) (hu : LinearIndependent K (fun i : Fin m ↦ (f ^ (i : ℕ)) v))
    {Z : Submodule K V} {ι : Type} [Finite ι] (c : DivRingJordanChains f Z ι)
    (hdisj : Disjoint (span K (Set.range (fun i : Fin m ↦ (f ^ (i : ℕ)) v))) Z) :
    ∃ (ι' : Type) (_ : Finite ι'),
      Nonempty (DivRingJordanChains f
        (span K (Set.range (fun i : Fin m ↦ (f ^ (i : ℕ)) v)) ⊔ Z) ι') := by
  rw [← c.span_eq] at hdisj ⊢
  let len₁ : Unit ⊕ ι → ℕ := Sum.elim (fun _ ↦ m) c.len
  let head₁ : Unit ⊕ ι → V := Sum.elim (fun _ ↦ v) c.head
  let F₁ (p : Σ i : Unit, Fin (len₁ (.inl i))) : V := (f ^ (p.2 : ℕ)) v
  let F₂ (p : Σ i : ι, Fin (len₁ (.inr i))) : V := (f ^ (p.2 : ℕ)) (c.head p.1)
  have hF : (fun p : Σ s, Fin (len₁ s) ↦ (f ^ (p.2 : ℕ)) (head₁ p.1)) =
      Sum.elim F₁ F₂ ∘ Equiv.sumSigmaDistrib (fun s ↦ Fin (len₁ s)) := by
    funext p
    rcases p with ⟨s | i, j⟩ <;> simp [F₁, F₂, head₁]
  let e := (Equiv.uniqueSigma (fun i : Unit ↦ Fin (len₁ (.inl i)))).symm
  have h₁ : LinearIndependent K F₁ := (linearIndependent_equiv e).mp hu
  have hr₁ : Set.range F₁ = Set.range (fun i : Fin m ↦ (f ^ (i : ℕ)) v) :=
    (EquivLike.range_comp F₁ e).symm
  refine ⟨Unit ⊕ ι, inferInstance, ⟨⟨len₁, head₁, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro (_ | i)
    exacts [hm, c.len_pos i]
  · rintro (_ | i)
    exacts [hv, c.pow_len_apply_head i]
  · rw [hF, linearIndependent_equiv]
    refine h₁.sum_type c.linearIndependent ?_
    rwa [hr₁]
  · rw [hF, EquivLike.range_comp, Set.Sum.elim_range, span_union, hr₁]
    rfl

/-- Halmos §57 invariant complement over a division ring: if `f ^ m` kills the `f`-invariant
submodule `Z`, `v ∈ Z`, and `φ ((f ^ (m - 1)) v) ≠ 0`, then the chain of `v` is linearly
independent and `Z` splits as the direct sum of the chain span and an `f`-invariant complement
`Z'` with `finrank K Z' + m = finrank K Z`. -/
private theorem invariant_complement_divRing [FiniteDimensional K V] {m : ℕ} {Z : Submodule K V}
    (hZ : ∀ x ∈ Z, f x ∈ Z) (hfm : ∀ x ∈ Z, (f ^ m) x = 0) {v : V} (hvZ : v ∈ Z)
    (φ : Module.Dual K V) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K (fun i : Fin m ↦ (f ^ (i : ℕ)) v) ∧
    ∃ Z' : Submodule K V, (∀ x ∈ Z', f x ∈ Z') ∧
      Disjoint (span K (Set.range (fun i : Fin m ↦ (f ^ (i : ℕ)) v))) Z' ∧
      span K (Set.range (fun i : Fin m ↦ (f ^ (i : ℕ)) v)) ⊔ Z' = Z ∧
      finrank K Z' + m = finrank K Z := by
  set u : Fin m → V := fun i ↦ (f ^ (i : ℕ)) v
  set Φ : V →ₗ[K] Fin m → K := LinearMap.pi (fun j ↦ φ ∘ₗ f ^ (j : ℕ)) with hΦ
  have hΦu : LinearIndependent K (Φ ∘ u) :=
    linearIndependent_dual_pow_apply_divRing φ (hfm v hvZ) hφ
  have hu : LinearIndependent K u := hΦu.of_comp Φ
  have hdisj : Disjoint (span K (Set.range u)) (LinearMap.ker Φ) :=
    Submodule.range_ker_disjoint hΦu
  have hC : finrank K (span K (Set.range u)) = m := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq
    (span K (Set.range u)) (Z ⊓ LinearMap.ker Φ)
  rw [(hdisj.mono_right inf_le_right).eq_bot, finrank_bot] at h4
  have hsup : span K (Set.range u) ⊔ (Z ⊓ LinearMap.ker Φ) = Z := by
    have hCZ : span K (Set.range u) ≤ Z := by
      refine span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      simp only [u, SetLike.mem_coe, _root_.pow_apply_eq_iterate]
      exact Set.MapsTo.iterate hZ i hvZ
    have hrange : finrank K (LinearMap.range Φ) ≤ m :=
      (Submodule.finrank_le _).trans (by simp)
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq Z (LinearMap.ker Φ)
    have h3 := Submodule.finrank_le (Z ⊔ LinearMap.ker Φ)
    exact Submodule.eq_of_le_of_finrank_le (sup_le hCZ inf_le_left) (by omega)
  refine ⟨hu, Z ⊓ LinearMap.ker Φ, ?_, hdisj.mono_right inf_le_right, hsup, by
    rw [hsup] at h4; omega⟩
  intro x hx
  rw [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  refine ⟨hZ x hx.1, funext fun j ↦ ?_⟩
  simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply]
  rw [← _root_.mul_apply_eq_comp, ← pow_succ]
  by_cases hj : (j : ℕ) + 1 < m
  · exact congrFun hx.2 ⟨j + 1, hj⟩
  · rw [show (j : ℕ) + 1 = m by omega, hfm x hx.1, map_zero]

/-- Any nonzero vector in a vector space over a division ring is separated from zero by a linear
functional. -/
private theorem exists_dual_apply_ne_zero_divRing {w : V} (hw : w ≠ 0) :
    ∃ φ : Module.Dual K V, φ w ≠ 0 := by
  let b := Module.Free.chooseBasis K V
  have hrepr : b.repr w ≠ 0 := fun h ↦ hw (b.repr.injective (h.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr w i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨b.coord i, hi⟩

/-- Every `f`-invariant submodule `Z` of a finite-dimensional vector space over a division ring,
for a nilpotent endomorphism `f`, is spanned by linearly independent Jordan chains. -/
private theorem exists_divRingJordanChains [FiniteDimensional K V] (hf : IsNilpotent f)
    (Z : Submodule K V) (hZ : ∀ x ∈ Z, f x ∈ Z) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (DivRingJordanChains f Z ι) := by
  classical
  induction hd : finrank K Z using Nat.strong_induction_on generalizing Z with
  | _ d ih =>
    have hex : ∃ k, Z ≤ LinearMap.ker (f ^ k) := by
      obtain ⟨n, hn⟩ := hf
      exact ⟨n, by simp [hn]⟩
    set m := Nat.find hex
    have hfm (x : V) (hx : x ∈ Z) : (f ^ m) x = 0 := Nat.find_spec hex hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim,
        linearIndependent_empty_type, ?_⟩⟩⟩
      rw [Set.range_eq_empty, span_empty, eq_comm, eq_bot_iff]
      intro x hx
      simpa [h0] using hfm x hx
    obtain ⟨v, hvZ, hv⟩ : ∃ v ∈ Z, (f ^ (m - 1)) v ≠ 0 := by
      have hmin := Nat.find_min hex (show m - 1 < m by omega)
      rw [IsConcreteLE.not_le_iff_exists] at hmin
      obtain ⟨v, hvZ, hvker⟩ := hmin
      exact ⟨v, hvZ, by simpa [LinearMap.mem_ker] using hvker⟩
    obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero_divRing (K := K) hv
    obtain ⟨hu, Z', hZ', hdisj, hsup, hdim⟩ := invariant_complement_divRing hZ hfm hvZ φ hφ
    obtain ⟨ι, _, ⟨c⟩⟩ := ih _ (by omega) Z' hZ' rfl
    obtain ⟨ι', _, ⟨c'⟩⟩ := exists_divRingJordanChains_sup hpos (hfm v hvZ) hu c hdisj
    exact ⟨ι', inferInstance, ⟨{ c' with span_eq := c'.span_eq.trans hsup }⟩⟩

/-- Every nilpotent endomorphism of a finite-dimensional vector space over a division ring admits
a finite Jordan-chain basis. -/
theorem exists_jordanChainBasis_of_divisionRing [FiniteDimensional K V] (hf : IsNilpotent f) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (f.JordanChainBasis ι) := by
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_divRingJordanChains hf ⊤ (fun _ _ ↦ mem_top)
  exact ⟨ι, .ofFinite ι,
    ⟨⟨c.len, c.head, c.len_pos, c.pow_len_apply_head, c.linearIndependent, c.span_eq⟩⟩⟩

/-- An endomorphism of a finite-dimensional vector space over a division ring is nilpotent if and
only if it admits a finite Jordan-chain basis. -/
theorem isNilpotent_iff_exists_jordanChainBasis_of_divisionRing [FiniteDimensional K V] :
    IsNilpotent f ↔ ∃ (ι : Type) (_ : Fintype ι), Nonempty (f.JordanChainBasis ι) :=
  ⟨exists_jordanChainBasis_of_divisionRing, fun ⟨_, _, ⟨c⟩⟩ ↦ c.isNilpotent⟩

end DivisionRingJordanChain

/-! ### Nilpotent Jordan normal form and rank over a division ring -/

section DivisionRingMatrixJNF

/-- Canonical `Dᵐᵒᵖ`-linear equivalence `(n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ)` acting entrywise by
`MulOpposite.op`. -/
private def piOpEquiv (n D : Type*) [Semiring D] : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext i
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private lemma finite_pi_op (n D : Type*) [Finite n] [DivisionRing D] :
    Module.Finite Dᵐᵒᵖ (n → D) :=
  Module.Finite.equiv (piOpEquiv n D).symm

private lemma finrank_pi_op (n D : Type*) [Fintype n] [DivisionRing D] :
    Module.finrank Dᵐᵒᵖ (n → D) = Fintype.card n :=
  (piOpEquiv n D).finrank_eq.trans (Module.finrank_pi Dᵐᵒᵖ)

private lemma rightMulVecLin_pow {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (A : Matrix m m R) (k : ℕ) :
    (A ^ k).rightMulVecLin = A.rightMulVecLin ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.rightMulVecLin_one]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.rightMulVecLin_mul, ih]
    rfl

private lemma isNilpotent_rightMulVecLin {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    {A : Matrix m m R} (hA : IsNilpotent A) : IsNilpotent A.rightMulVecLin := by
  obtain ⟨k, hk⟩ := hA
  exact ⟨k, by rw [← rightMulVecLin_pow, hk, Matrix.rightMulVecLin_zero]⟩

/-- Action of a block-diagonal matrix of `singleJordanAndZeros (r i) 0` blocks on a standard basis
vector indexed via `Fin.cast hsum ∘ finSigmaFinEquiv`. -/
private lemma sigmaBlockDiag_singleJordanZero_mulVec_single {R : Type*} [Ring R]
    {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i : Fin p, r i = n) (k : Fin p) (j : Fin (r k)) :
    Matrix.sigmaBlockDiag r hsum (fun i ↦ singleJordanAndZeros (R := R) (r i) 0) *ᵥ
        Pi.single (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) 1 =
      if h : (j : ℕ) + 1 < r k then
        Pi.single (Fin.cast hsum (finSigmaFinEquiv ⟨k, ⟨j.1 + 1, h⟩⟩)) 1
      else 0 := by
  let σ : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hσ_apply : ∀ (a : Fin p) (b : Fin (r a)),
      σ ⟨a, b⟩ = Fin.cast hsum (finSigmaFinEquiv ⟨a, b⟩) := fun _ _ ↦ rfl
  ext idx
  obtain ⟨⟨k', i'⟩, rfl⟩ := σ.surjective idx
  rw [Matrix.mulVec_single_one, Matrix.col_apply, hσ_apply k' i']
  by_cases hkk : k' = k
  · subst hkk
    rw [Matrix.sigmaBlockDiag_apply_same, singleJordanAndZeros_apply, tsub_zero]
    split_ifs with h1 h2 h3
    · have hσeq : Fin.cast hsum (finSigmaFinEquiv ⟨k', i'⟩) =
          Fin.cast hsum (finSigmaFinEquiv ⟨k', ⟨j.1 + 1, h2⟩⟩) := by
        congr 2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h1.1))
      rw [hσeq, Pi.single_eq_same]
    · exact absurd h1.2 h2
    · symm
      refine Pi.single_eq_of_ne (fun heq ↦ ?_) _
      rw [← hσ_apply, ← hσ_apply] at heq
      exact h1 ⟨congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (σ.injective heq)).2), h3⟩
    · rfl
  · rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ hkk]
    split_ifs with h1
    · symm
      refine Pi.single_eq_of_ne (fun heq ↦ ?_) _
      rw [← hσ_apply, ← hσ_apply] at heq
      exact hkk (Sigma.mk.inj_iff.mp (σ.injective heq)).1
    · rfl

/-- Similar square matrices over a division ring have equal division-ring rank. -/
theorem divRingRank_eq_of_isSimilar {n D : Type*} [DecidableEq n] [Fintype n] [DivisionRing D]
    {A B : Matrix n n D} (hAB : Matrix.IsSimilar A B) :
    A.divRingRank = B.divRingRank := by
  obtain ⟨P, rfl⟩ := hAB
  have hinv : IsUnit P.inv := ⟨P⁻¹, rfl⟩
  rw [Matrix.divRingRank_eq_of_mul_isUnit hinv, Matrix.divRingRank_eq_of_isUnit_mul P.isUnit]

/-- Every nilpotent square matrix `A` over an arbitrary division ring `D` is similar to a
block-diagonal matrix of lower nilpotent Jordan blocks `singleJordanAndZeros (r i) 0` of positive
sizes `r i` summing to `n`, and its division-ring rank equals `∑ i, (r i - 1)`. -/
theorem exists_isSimilar_sigmaBlockDiag_singleJordanZero_of_divisionRing
    {D : Type*} [DivisionRing D] {n : ℕ} (A : Matrix (Fin n) (Fin n) D) (hA : IsNilpotent A) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i : Fin p, r i = n),
      (∀ i, 0 < r i) ∧
      Matrix.IsSimilar A (Matrix.sigmaBlockDiag r hsum fun i ↦ singleJordanAndZeros (r i) 0) ∧
      A.divRingRank = ∑ i, (r i - 1) := by
  have : FiniteDimensional Dᵐᵒᵖ (Fin n → D) := finite_pi_op (Fin n) D
  obtain ⟨ι, hFin, ⟨c⟩⟩ :=
    exists_jordanChainBasis_of_divisionRing (isNilpotent_rightMulVecLin hA)
  let p : ℕ := Fintype.card ι
  let e : ι ≃ Fin p := Fintype.equivFin ι
  let r : Fin p → ℕ := fun k ↦ c.len (e.symm k)
  have hr_pos : ∀ k : Fin p, 0 < r k := fun k ↦ c.len_pos (e.symm k)
  have hsum : ∑ k : Fin p, r k = n := by
    calc
      ∑ k : Fin p, r k = ∑ i : ι, c.len i := Equiv.sum_comp e.symm c.len
      _ = Module.finrank Dᵐᵒᵖ (Fin n → D) := c.finrank_eq_sum_len.symm
      _ = n := (finrank_pi_op (Fin n) D).trans (Fintype.card_fin n)
  let σ : (Σ k : Fin p, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let τ : (Σ k : Fin p, Fin (r k)) ≃ (Σ i : ι, Fin (c.len i)) :=
    Equiv.sigmaCongr e.symm (fun _ ↦ Equiv.refl _)
  let b : Module.Basis (Fin n) Dᵐᵒᵖ (Fin n → D) := c.basis.reindex (τ.symm.trans σ)
  have hb_apply : ∀ (k : Fin p) (j : Fin (r k)),
      b (σ ⟨k, j⟩) = c.basis ⟨e.symm k, j⟩ := fun k j ↦ by
    have hτ : τ ⟨k, j⟩ = ⟨e.symm k, j⟩ := rfl
    simp [b, Module.Basis.reindex_apply, hτ]
  let P : Matrix (Fin n) (Fin n) D := Matrix.of fun a col ↦ b col a
  have hP_col : ∀ col : Fin n, P.col col = b col := fun col ↦ by
    ext a
    rfl
  have hP_single : ∀ col : Fin n, P *ᵥ Pi.single col 1 = b col := fun col ↦ by
    rw [Matrix.mulVec_single_one, hP_col]
  have hP_unit : IsUnit P := by
    rw [Matrix.isUnit_iff_injective_rightMulVecLin]
    intro x y hxy
    have hdiff : P *ᵥ (x - y) = 0 := by
      have h := congrArg (fun v ↦ v - P *ᵥ y) hxy
      simpa [Matrix.rightMulVecLin_apply, Matrix.mulVec_sub] using h
    rw [Matrix.mulVec_eq_sum_smul_col] at hdiff
    have hlin : ∑ col : Fin n, MulOpposite.op ((x - y) col) • b col = 0 := by
      simpa [hP_col] using hdiff
    have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hlin
    ext col
    have hcol : MulOpposite.op ((x - y) col) = 0 := hzero col
    have hsub : x col - y col = 0 := MulOpposite.op_injective hcol
    exact sub_eq_zero.mp hsub
  let J : Matrix (Fin n) (Fin n) D :=
    Matrix.sigmaBlockDiag r hsum (fun i ↦ singleJordanAndZeros (r i) 0)
  have hAP : A * P = P * J := by
    rw [matrix_eq_iff_mulVec_single]
    intro col
    obtain ⟨⟨k, j⟩, rfl⟩ := σ.surjective col
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_single, hb_apply]
    have hleft : A *ᵥ c.basis ⟨e.symm k, j⟩ =
        if h : (j : ℕ) + 1 < r k then c.basis ⟨e.symm k, ⟨j.1 + 1, h⟩⟩ else 0 := by
      simpa [Matrix.rightMulVecLin_apply, r] using c.apply_basis (e.symm k) j
    have hJ : J *ᵥ Pi.single (σ ⟨k, j⟩) 1 =
        if h : (j : ℕ) + 1 < r k then Pi.single (σ ⟨k, ⟨j.1 + 1, h⟩⟩) 1 else 0 :=
      sigmaBlockDiag_singleJordanZero_mulVec_single r hsum k j
    rw [hleft, hJ]
    split_ifs with hj
    · rw [hP_single, hb_apply]
    · rw [Matrix.mulVec_zero]
  have hsim : Matrix.IsSimilar A J := by
    obtain ⟨U, hU⟩ := hP_unit
    rw [Matrix.isSimilar_iff]
    refine ⟨U⁻¹, ?_⟩
    change U.inv * A * U.val = J
    calc
      U.inv * A * U.val = U.inv * (A * U.val) := mul_assoc _ _ _
      _ = U.inv * (U.val * J) := by rw [hU, hAP]
      _ = (U.inv * U.val) * J := (mul_assoc _ _ _).symm
      _ = J := by rw [U.inv_val, one_mul]
  have hrank : A.divRingRank = ∑ k : Fin p, (r k - 1) := by
    calc
      A.divRingRank = Module.finrank Dᵐᵒᵖ (LinearMap.range A.rightMulVecLin) := rfl
      _ = Module.finrank Dᵐᵒᵖ (LinearMap.range (A.rightMulVecLin ^ 1)) := by rw [pow_one]
      _ = ∑ i : ι, (c.len i - 1) := c.finrank_range_pow 1
      _ = ∑ k : Fin p, (r k - 1) := (Equiv.sum_comp e.symm (fun i ↦ c.len i - 1)).symm
  exact ⟨p, r, hsum, hr_pos, hsim, hrank⟩

end DivisionRingMatrixJNF

end Papers.arxiv_2301_06106
