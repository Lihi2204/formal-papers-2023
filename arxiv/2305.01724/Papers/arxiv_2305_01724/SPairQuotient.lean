/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.ChainCriterion
public import Mathlib.GroupTheory.Coset.Card
public import Papers.arxiv_2305_01724.SPairConstruction

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Incidence Subgroups, Coset Uniqueness, and `S(M, N) = P(M, N)`

Formalization of the incidence subgroup `∏ Sym(I_j)` and diagonal subgroup `H`, coset invariance
of `L(σ, τ)`, uniqueness of `P_{σ, ·}` and `P_{·, τ}` up to cosets, the quotient expansion
`P(M, N)`, the identity `S(M, N) = P(M, N)`, one-step S-polynomial chains under sufficiently small
leading terms, and concrete intended-domain examples.

## Main declarations

* `Papers.arxiv_2305_01724.MinorPair.incidSubgroup`,
  `Papers.arxiv_2305_01724.MinorPair.diagH`,
  `Papers.arxiv_2305_01724.MinorPair.L_poly_eq_of_leftRel`,
  `Papers.arxiv_2305_01724.MinorPair.P_row_eq_iff`,
  `Papers.arxiv_2305_01724.MinorPair.P_col_eq_iff`: incidence subgroup and uniqueness.
* `Papers.arxiv_2305_01724.MinorPair.P_rowQuot`,
  `Papers.arxiv_2305_01724.MinorPair.P_colQuot`,
  `Papers.arxiv_2305_01724.MinorPair.P_MN`,
  `Papers.arxiv_2305_01724.MinorPair.sPolynomial_minorM_minorN_eq_P_MN`,
  `Papers.arxiv_2305_01724.MinorPair.HasSufficientlySmallLeadingTerms`,
  `Papers.arxiv_2305_01724.MinorPair.hasSPolynomialChain_of_hasSufficientlySmallLeadingTerms`:
  `S(M, N) = P(M, N)` and one-step S-polynomial chains.
* `Papers.arxiv_2305_01724.example1Pair`, `Papers.arxiv_2305_01724.fourVertexExamplePair`:
  concrete intended-domain witnesses.

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 2.2,
2.4, and 2.6:
* Definition , Lemma  → `incidSubgroup`, `diagH`,
  `L_exp_eq_of_leftRel`, `L_poly_eq_of_leftRel`.
* Proposition  → `P_row_eq_of_leftRel`, `P_col_eq_of_leftRel`, `P_row_eq_iff`,
  `P_col_eq_iff`.
* Definition , Proposition  → `P_rowQuot`, `P_colQuot`, `P_MN`,
  `sPolynomial_minorM_minorN_eq_P_MN`, `HasSufficientlySmallLeadingTerms`,
  `hasSPolynomialChain_of_hasSufficientlySmallLeadingTerms`.
* Example  → `example1Pair`, `example1Pair_l_eq`,
  `example1Pair_sPolynomial_eq_P_MN`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder Matrix

section ImportedBridge
variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}
private theorem phiSink_page (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).page = inArrows Q γ c.arrowIdx := rfl
private theorem phiSink_row_val (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).row.val = r.val := rfl
private theorem phiSink_col_val (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).col.val = c.col.val := rfl
private theorem phiSource_page (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).page = outArrows Q γ r.arrowIdx := rfl
private theorem phiSource_row_val (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).row.val = r.row.val := rfl
private theorem phiSource_col_val (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).col.val = c.val := rfl
private theorem pseudoMinor_eq_det (K : Type*) [CommRing K] {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    pseudoMinor Q m K γ rows cols = (pseudoSubmatrix Q m K γ rows cols).det := rfl
end ImportedBridge

namespace MinorPair

/-! ### 5. Incidence subgroup, coset invariance, and uniqueness of `P_row` / `P_col` -/

/-- Incidence permutation subgroup `∏ Sym(I_j) ≤ Sym_l` supported in `S_M ∩ S_N` and preserving
pages. -/
noncomputable def incidSubgroup (mp : MinorPair) : Subgroup (Equiv.Perm (Fin mp.l)) where
  carrier := {π | (∀ i, i ∉ mp.S_M ∩ mp.S_N → π i = i) ∧
    ∀ i, (mp.pt (π i)).page = (mp.pt i).page}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' h₁ h₂ := ⟨fun i hi ↦ by simp [h₂.1 i hi, h₁.1 i hi],
    fun i ↦ by rw [Equiv.Perm.mul_apply, h₁.2, h₂.2]⟩
  inv_mem' {π} h := ⟨fun i hi ↦ Equiv.symm_apply_eq π |>.mpr (h.1 i hi).symm,
    fun i ↦ by have h2 := h.2 (π⁻¹ i); simpa using h2.symm⟩

noncomputable instance instDecidablePredMemIncid (mp : MinorPair) :
    DecidablePred (· ∈ mp.incidSubgroup) :=
  fun π ↦ inferInstanceAs (Decidable
    ((∀ i, i ∉ mp.S_M ∩ mp.S_N → π i = i) ∧ ∀ i, (mp.pt (π i)).page = (mp.pt i).page))
noncomputable instance instFintypeIncid (mp : MinorPair) : Fintype mp.incidSubgroup :=
  Subtype.fintype (· ∈ mp.incidSubgroup)
theorem mem_incidSubgroup_iff (mp : MinorPair) (π : Equiv.Perm (Fin mp.l)) :
    π ∈ mp.incidSubgroup ↔
      (∀ i, i ∉ mp.S_M ∩ mp.S_N → π i = i) ∧ ∀ i, (mp.pt (π i)).page = (mp.pt i).page := Iff.rfl
theorem incidSubgroup_le_symM (mp : MinorPair) : mp.incidSubgroup ≤ mp.symM :=
  fun _ h i hi ↦ h.1 i fun hmem ↦ hi (Finset.mem_inter.mp hmem).1
theorem incidSubgroup_le_symN (mp : MinorPair) : mp.incidSubgroup ≤ mp.symN :=
  fun _ h i hi ↦ h.1 i fun hmem ↦ hi (Finset.mem_inter.mp hmem).2

/-- `∏ Sym(I_j)` viewed as a subgroup of `Sym(S_M)`. -/
noncomputable def incidSubgroupM (mp : MinorPair) : Subgroup mp.symM :=
  mp.incidSubgroup.subgroupOf mp.symM
/-- `∏ Sym(I_j)` viewed as a subgroup of `Sym(S_N)`. -/
noncomputable def incidSubgroupN (mp : MinorPair) : Subgroup mp.symN :=
  mp.incidSubgroup.subgroupOf mp.symN
noncomputable instance instDecidablePredMemIncidM (mp : MinorPair) :
    DecidablePred (· ∈ mp.incidSubgroupM) :=
  fun σ ↦ inferInstanceAs (Decidable (σ.1 ∈ mp.incidSubgroup))
noncomputable instance instDecidablePredMemIncidN (mp : MinorPair) :
    DecidablePred (· ∈ mp.incidSubgroupN) :=
  fun τ ↦ inferInstanceAs (Decidable (τ.1 ∈ mp.incidSubgroup))
noncomputable instance instFintypeIncidM (mp : MinorPair) : Fintype mp.incidSubgroupM :=
  Subtype.fintype (· ∈ mp.incidSubgroupM)
noncomputable instance instFintypeIncidN (mp : MinorPair) : Fintype mp.incidSubgroupN :=
  Subtype.fintype (· ∈ mp.incidSubgroupN)

theorem card_incidSubgroupM (mp : MinorPair) :
    Fintype.card mp.incidSubgroupM = Fintype.card mp.incidSubgroup :=
  Fintype.card_congr ⟨fun σ ↦ ⟨σ.1.1, σ.2⟩, fun π ↦ ⟨⟨π.1, mp.incidSubgroup_le_symM π.2⟩, π.2⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
theorem card_incidSubgroupN (mp : MinorPair) :
    Fintype.card mp.incidSubgroupN = Fintype.card mp.incidSubgroup :=
  Fintype.card_congr ⟨fun τ ↦ ⟨τ.1.1, τ.2⟩, fun π ↦ ⟨⟨π.1, mp.incidSubgroup_le_symN π.2⟩, π.2⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Diagonal incidence subgroup `H = {(π, π) : π ∈ ∏ Sym(I_j)} ≤ Sym(S_M) × Sym(S_N)`. -/
noncomputable def diagH (mp : MinorPair) : Subgroup (mp.symM × mp.symN) where
  carrier := {p | ∃ π ∈ mp.incidSubgroup, p.1.1 = π ∧ p.2.1 = π}
  one_mem' := ⟨1, mp.incidSubgroup.one_mem, rfl, rfl⟩
  mul_mem' := by
    rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ ⟨π₁, h₁, hp11, hp12⟩ ⟨π₂, h₂, hp21, hp22⟩
    refine ⟨π₁ * π₂, mp.incidSubgroup.mul_mem h₁ h₂, ?_, ?_⟩
    · change σ₁.1 * σ₂.1 = π₁ * π₂; rw [hp11, hp21]
    · change τ₁.1 * τ₂.1 = π₁ * π₂; rw [hp12, hp22]
  inv_mem' := by
    rintro ⟨σ, τ⟩ ⟨π, h, hp1, hp2⟩
    refine ⟨π⁻¹, mp.incidSubgroup.inv_mem h, ?_, ?_⟩
    · change σ.1⁻¹ = π⁻¹; rw [hp1]
    · change τ.1⁻¹ = π⁻¹; rw [hp2]

private theorem L_exp_mul_incid (mp : MinorPair) (σ : mp.symM) (τ : mp.symN)
    {π : Equiv.Perm (Fin mp.l)} (hπ : π ∈ mp.incidSubgroup) :
    mp.L_exp (σ * ⟨π, mp.incidSubgroup_le_symM hπ⟩) (τ * ⟨π, mp.incidSubgroup_le_symN hπ⟩) =
      mp.L_exp σ τ := by
  rw [L_exp_def, L_exp_def]
  exact Fintype.sum_equiv π _ _ fun i ↦ congrArg (fun x ↦ Finsupp.single x 1)
    (LatticePoint.ext_val (by rw [actPt_page, actPt_page]; exact (hπ.2 i).symm) rfl rfl)

/-- Left cosets of `diagH` preserve `L_exp`. -/
theorem L_exp_eq_of_leftRel (mp : MinorPair) {g g' : mp.symM × mp.symN}
    (hrel : (g : (mp.symM × mp.symN) ⧸ mp.diagH) = g') : mp.L_exp g.1 g.2 = mp.L_exp g'.1 g'.2 := by
  obtain ⟨π, hπ, h1, h2⟩ := QuotientGroup.eq.mp hrel
  have hg1 : g'.1 = g.1 * ⟨π, mp.incidSubgroup_le_symM hπ⟩ := Subtype.ext <| by
    have h := congrArg (g.1.1 * ·) h1
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] using h
  have hg2 : g'.2 = g.2 * ⟨π, mp.incidSubgroup_le_symN hπ⟩ := Subtype.ext <| by
    have h := congrArg (g.2.1 * ·) h2
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] using h
  rw [hg1, hg2]; exact (mp.L_exp_mul_incid g.1 g.2 hπ).symm

/-- Left cosets of `diagH` preserve `L(σ, τ)`. -/
theorem L_poly_eq_of_leftRel (mp : MinorPair) (K : Type*) [CommRing K]
    {g g' : mp.symM × mp.symN} (hrel : (g : (mp.symM × mp.symN) ⧸ mp.diagH) = g') :
    mp.L_poly K g.1 g.2 = mp.L_poly K g'.1 g'.2 := by
  rw [L_poly_eq_monomial, L_poly_eq_monomial, mp.L_exp_eq_of_leftRel hrel]

private theorem sign_mul_pair_cancel (a b p : ℤˣ) :
    ((a : ℤ) * (p : ℤ)) * ((b : ℤ) * (p : ℤ)) = (a : ℤ) * (b : ℤ) := by
  have hp : (p : ℤ) * (p : ℤ) = 1 := by rcases Int.units_eq_one_or p with rfl | rfl <;> rfl
  calc ((a : ℤ) * (p : ℤ)) * ((b : ℤ) * (p : ℤ)) = ((a : ℤ) * (b : ℤ)) * ((p : ℤ) * (p : ℤ)) := by
        ring
    _ = (a : ℤ) * (b : ℤ) := by rw [hp, mul_one]

/-- Left cosets of `incidSubgroupM` preserve `P_{σ, ·}`. -/
theorem P_row_eq_of_leftRel (mp : MinorPair) (K : Type*) [CommRing K] {σ σ' : mp.symM}
    (hrel : (σ : mp.symM ⧸ mp.incidSubgroupM) = σ') : mp.P_row K σ = mp.P_row K σ' := by
  have hmem : σ⁻¹ * σ' ∈ mp.incidSubgroupM := QuotientGroup.eq.mp hrel
  have hmem' : (σ⁻¹ * σ').1 ∈ mp.incidSubgroup := hmem
  let πM : mp.symM := ⟨(σ⁻¹ * σ').1, mp.incidSubgroup_le_symM hmem'⟩
  let πN : mp.symN := ⟨(σ⁻¹ * σ').1, mp.incidSubgroup_le_symN hmem'⟩
  have hσ' : σ' = σ * πM := Subtype.ext <| by simp [πM]
  rw [P_row_def, P_row_def]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight πN)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hL : mp.L_poly K σ' (Equiv.mulRight πN τ) = mp.L_poly K σ τ := by
    change mp.L_poly K σ' (τ * πN) = mp.L_poly K σ τ
    rw [hσ', L_poly_eq_monomial, L_poly_eq_monomial, mp.L_exp_mul_incid σ τ hmem']
  change _ = ((Equiv.Perm.sign σ'.1 : ℤ) * (Equiv.Perm.sign (τ * πN).1 : ℤ)) •
    mp.L_poly K σ' (Equiv.mulRight πN τ)
  rw [hL, hσ']
  have hs : (Equiv.Perm.sign (σ * πM).1 : ℤ) * (Equiv.Perm.sign (τ * πN).1 : ℤ) =
      (Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ) := by
    have hπM : (σ * πM).1 = σ.1 * (σ⁻¹ * σ').1 := rfl
    have hπN : (τ * πN).1 = τ.1 * (σ⁻¹ * σ').1 := rfl
    rw [hπM, hπN, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Units.val_mul, Units.val_mul]
    exact sign_mul_pair_cancel (Equiv.Perm.sign σ.1) (Equiv.Perm.sign τ.1)
      (Equiv.Perm.sign (σ⁻¹ * σ').1)
  rw [hs]

/-- Left cosets of `incidSubgroupN` preserve `P_{·, τ}`. -/
theorem P_col_eq_of_leftRel (mp : MinorPair) (K : Type*) [CommRing K] {τ τ' : mp.symN}
    (hrel : (τ : mp.symN ⧸ mp.incidSubgroupN) = τ') : mp.P_col K τ = mp.P_col K τ' := by
  have hmem : τ⁻¹ * τ' ∈ mp.incidSubgroupN := QuotientGroup.eq.mp hrel
  have hmem' : (τ⁻¹ * τ').1 ∈ mp.incidSubgroup := hmem
  let πM : mp.symM := ⟨(τ⁻¹ * τ').1, mp.incidSubgroup_le_symM hmem'⟩
  let πN : mp.symN := ⟨(τ⁻¹ * τ').1, mp.incidSubgroup_le_symN hmem'⟩
  have hτ' : τ' = τ * πN := Subtype.ext <| by simp [πN]
  rw [P_col_def, P_col_def]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight πM)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hL : mp.L_poly K (Equiv.mulRight πM σ) τ' = mp.L_poly K σ τ := by
    change mp.L_poly K (σ * πM) τ' = mp.L_poly K σ τ
    rw [hτ', L_poly_eq_monomial, L_poly_eq_monomial, mp.L_exp_mul_incid σ τ hmem']
  change _ = ((Equiv.Perm.sign (σ * πM).1 : ℤ) * (Equiv.Perm.sign τ'.1 : ℤ)) •
    mp.L_poly K (Equiv.mulRight πM σ) τ'
  rw [hL, hτ']
  have hs : (Equiv.Perm.sign (σ * πM).1 : ℤ) * (Equiv.Perm.sign (τ * πN).1 : ℤ) =
      (Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ) := by
    have hπM : (σ * πM).1 = σ.1 * (τ⁻¹ * τ').1 := rfl
    have hπN : (τ * πN).1 = τ.1 * (τ⁻¹ * τ').1 := rfl
    rw [hπM, hπN, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Units.val_mul, Units.val_mul]
    exact sign_mul_pair_cancel (Equiv.Perm.sign σ.1) (Equiv.Perm.sign τ.1)
      (Equiv.Perm.sign (τ⁻¹ * τ').1)
  rw [hs]

private theorem zsmul_monomial_one {σ K : Type*} [CommRing K] (n : ℤ) (a : σ →₀ ℕ) :
    n • monomial a (1 : K) = monomial a (n : K) := by
  classical
  ext d; rw [MvPolynomial.coeff_smul, coeff_monomial, coeff_monomial]; split_ifs <;> simp

private theorem monomial_mul_det_eq_inv {α β γ K : Type*} [CommRing K]
    [Nontrivial K] {f : α × β → γ} (hf : Function.Injective f) {u : ℕ} (hu : 2 ≤ u)
    {a₁ a₂ : Fin u → α} {b : Fin u → β} (ha₁ : Function.Injective a₁)
    (hb : Function.Injective b) {m₁ m₂ : γ →₀ ℕ} {ε₁ ε₂ : ℤˣ}
    (heq :
      (ε₁ : ℤ) • (monomial m₁ (1 : K) * (Matrix.of fun i j ↦ MvPolynomial.X (f (a₁ i, b j))).det) =
        (ε₂ : ℤ) •
          (monomial m₂ (1 : K) * (Matrix.of fun i j ↦ MvPolynomial.X (f (a₂ i, b j))).det)) :
    m₁ = m₂ ∧ Function.Injective a₂ ∧ Set.range a₁ = Set.range a₂ := by
  classical
  let exp : (Fin u → α) → (γ →₀ ℕ) → Equiv.Perm (Fin u) → γ →₀ ℕ := fun a m π ↦
    m + ∑ i : Fin u, Finsupp.single (f (a i, b (π i))) 1
  have det_eq (a : Fin u → α) (m : γ →₀ ℕ) (ε : ℤˣ) :
      (ε : ℤ) • (monomial m (1 : K) * (Matrix.of fun i j ↦ MvPolynomial.X (f (a i, b j))).det) =
        ∑ π : Equiv.Perm (Fin u), monomial (exp a m π) ((ε * Equiv.Perm.sign π : ℤˣ) : K) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have ht : ∏ i : Fin u,
        (Matrix.of fun r c ↦ (MvPolynomial.X (f (a r, b c)) : MvPolynomial γ K))ᵀ (π i) i =
        ∏ i : Fin u, (MvPolynomial.X (f (a i, b (π i))) : MvPolynomial γ K) :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    have hp : ∏ i : Fin u, (MvPolynomial.X (f (a i, b (π i))) : MvPolynomial γ K) =
        monomial (∑ i : Fin u, Finsupp.single (f (a i, b (π i))) 1) (1 : K) := by
      rw [monomial_sum_one]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [ht, hp, Units.smul_def, mul_smul_comm, smul_smul, monomial_mul_monomial, mul_one,
      zsmul_monomial_one, Units.val_mul, Int.cast_mul]
  have exp_inj {a : Fin u → α} (ha : Function.Injective a) (m : γ →₀ ℕ) :
      Function.Injective (exp a m) := fun π₁ π₂ h ↦ by
    have hs := add_left_cancel h
    refine Equiv.Perm.ext fun i₀ ↦ ?_
    have hpos : 0 < (∑ i : Fin u, Finsupp.single (f (a i, b (π₁ i))) 1) (f (a i₀, b (π₁ i₀))) := by
      rw [Finset.sum_apply']
      exact lt_of_lt_of_le (by simp) (Finset.single_le_sum
        (f := fun i ↦ Finsupp.single (f (a i, b (π₁ i))) 1 (f (a i₀, b (π₁ i₀))))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    rw [hs, Finset.sum_apply'] at hpos
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hfeq : f (a i₀, b (π₁ i₀)) = f (a j, b (π₂ j)) := by
      by_contra hne; exact hj (Finsupp.single_eq_of_ne hne)
    have hp := Prod.ext_iff.mp (hf hfeq)
    have hji : i₀ = j := ha hp.1
    subst hji; exact hb hp.2
  have supp_eq {a : Fin u → α} (ha : Function.Injective a) (m : γ →₀ ℕ) (ε : ℤˣ) :
      ((ε : ℤ) • (monomial m (1 : K) *
        (Matrix.of fun i j ↦ MvPolynomial.X (f (a i, b j))).det)).support =
          Finset.univ.image (exp a m) := by
    rw [det_eq]; ext e; rw [mem_support_iff, coeff_sum, Finset.mem_image]
    refine ⟨fun hne ↦ ?_, fun ⟨π, _, hπ⟩ ↦ ?_⟩
    · obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; rw [coeff_monomial] at hπ
      exact ⟨π, Finset.mem_univ _, by by_contra hne'; exact hπ (ite_eq_right hne')⟩
    · subst hπ; rw [Finset.sum_eq_single π]
      · rw [coeff_monomial, ite_eq_left rfl]
        exact (Units.isUnit (Units.map (Int.castRingHom K).toMonoidHom
          (ε * Equiv.Perm.sign π))).ne_zero
      · intro π' _ hne; rw [coeff_monomial, ite_eq_right]; exact fun h ↦ hne (exp_inj ha m h)
      · intro h; exact (h (Finset.mem_univ π)).elim
  have ha₂ : Function.Injective a₂ := by
    by_contra hnot; rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    have hdet0 :
        (Matrix.of fun r c ↦ (MvPolynomial.X (f (a₂ r, b c)) : MvPolynomial γ K)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hij])
    rw [hdet0, mul_zero, smul_zero] at heq
    have h1supp := supp_eq ha₁ m₁ ε₁; rw [heq, support_zero] at h1supp
    have hmem : exp a₁ m₁ 1 ∈ Finset.univ.image (exp a₁ m₁) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 1)
    rw [← h1supp] at hmem; exact Finset.notMem_empty _ hmem
  have hsupp : Finset.univ.image (exp a₁ m₁) = Finset.univ.image (exp a₂ m₂) := by
    rw [← supp_eq ha₁ m₁ ε₁, ← supp_eq ha₂ m₂ ε₂, heq]
  have hm_le {x y : Fin u → α} (hy : Function.Injective y) {mx my : γ →₀ ℕ}
      (hs : Finset.univ.image (exp x mx) = Finset.univ.image (exp y my)) (q : γ) : mx q ≤ my q := by
    have hmin : ∃ π : Equiv.Perm (Fin u),
        (∑ i : Fin u, Finsupp.single (f (y i, b (π i))) 1) q = 0 := by
      by_cases hq : ∃ i₀ j₀ : Fin u, f (y i₀, b j₀) = q
      · obtain ⟨i₀, j₀, hq⟩ := hq
        obtain ⟨j₁, hj₁⟩ := Fintype.exists_ne_of_one_lt_card
          (by simpa using Nat.lt_of_lt_of_le Nat.one_lt_two hu) j₀
        let π : Equiv.Perm (Fin u) := if i₀ = j₀ then Equiv.swap j₀ j₁ else 1
        have hπi₀ : π i₀ ≠ j₀ := by by_cases h : i₀ = j₀ <;> simp [π, h, hj₁]
        refine ⟨π, ?_⟩
        rw [Finset.sum_apply']
        refine Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun hfk ↦ ?_
        have hp := Prod.ext_iff.mp (hf (hfk.symm.trans hq.symm))
        have hki : k = i₀ := hy hp.1
        subst hki; exact hπi₀ (hb hp.2)
      · push Not at hq; refine ⟨1, ?_⟩
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (Ne.symm (hq i i))
    obtain ⟨π, hπ⟩ := hmin
    have hmem : exp y my π ∈ Finset.univ.image (exp x mx) := by
      rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ π)
    obtain ⟨π', -, hπ'⟩ := Finset.mem_image.mp hmem
    have hq' := congrArg (fun g : γ →₀ ℕ ↦ g q) hπ'
    dsimp only [exp] at hq'; rw [Finsupp.add_apply, Finsupp.add_apply, hπ, add_zero] at hq'
    rw [← hq']; exact Nat.le_add_right _ _
  have hm_eq : m₁ = m₂ := by ext q; exact le_antisymm (hm_le ha₂ hsupp q) (hm_le ha₁ hsupp.symm q)
  have hsub {x y : Fin u → α} {mx my : γ →₀ ℕ} (hm : mx = my)
      (hs : Finset.univ.image (exp x mx) = Finset.univ.image (exp y my)) :
      Set.range x ⊆ Set.range y := by
    rintro _ ⟨i₀, rfl⟩
    have hmem : exp x mx 1 ∈ Finset.univ.image (exp y my) := by
      rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
    obtain ⟨π, -, hπ⟩ := Finset.mem_image.mp hmem
    have hsum : ∑ i : Fin u, Finsupp.single (f (y i, b (π i))) 1 =
        ∑ i : Fin u, Finsupp.single (f (x i, b i)) 1 := by simpa [exp, hm] using hπ
    have hpos : 0 < (∑ i : Fin u, Finsupp.single (f (x i, b i)) 1) (f (x i₀, b i₀)) := by
      rw [Finset.sum_apply']
      exact lt_of_lt_of_le (by simp) (Finset.single_le_sum
        (f := fun i ↦ Finsupp.single (f (x i, b i)) 1 (f (x i₀, b i₀)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    rw [← hsum, Finset.sum_apply'] at hpos
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hfeq : f (y j, b (π j)) = f (x i₀, b i₀) := by
      by_contra hne; exact hj (Finsupp.single_eq_of_ne (Ne.symm hne))
    exact ⟨j, (Prod.ext_iff.mp (hf hfeq)).1⟩
  exact ⟨hm_eq, ha₂, Set.Subset.antisymm (hsub hm_eq hsupp) (hsub hm_eq.symm hsupp.symm)⟩

private theorem outside_exp_eq_aux {mp : MinorPair} {A C : Finset (Fin mp.l)} (hC : C ⊆ A)
    {symA : Subgroup (Equiv.Perm (Fin mp.l))}
    (act : symA → Fin mp.l → LatticePoint mp.Q mp.m)
    (h1 : ∀ s s' : symA, ∀ i j, i ∈ A → j ∈ A → act s' j = act s i → i = j)
    (h2 : ∀ s s' : symA, ∀ i ∈ A, act s' i = act s i → s.1 i = s'.1 i)
    {s s' : symA} (hm : ∑ k ∈ C, Finsupp.single (act s k) 1 =
      ∑ k ∈ C, Finsupp.single (act s' k) 1) {k : Fin mp.l} (hk : k ∈ C) : s.1 k = s'.1 k := by
  have hpos : 0 < (∑ t ∈ C, Finsupp.single (act s t) 1) (act s k) := by
    rw [Finset.sum_apply']
    exact lt_of_lt_of_le (by simp) (Finset.single_le_sum
      (f := fun t ↦ Finsupp.single (act s t) 1 (act s k)) (fun _ _ ↦ Nat.zero_le _) hk)
  rw [hm, Finset.sum_apply'] at hpos
  obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hact : act s' k' = act s k := by
    by_contra hneq; exact hne (Finsupp.single_eq_of_ne (Ne.symm hneq))
  have hk_eq := h1 s s' k k' (hC hk) (hC hk') hact
  subst hk_eq; exact h2 s s' k (hC hk) hact

private theorem equalP_core {mp : MinorPair} {K : Type*} [CommRing K] [Nontrivial K]
    {A B : Finset (Fin mp.l)} (symA : Subgroup (Equiv.Perm (Fin mp.l)))
    (h_out : ∀ s : symA, ∀ i ∉ A, s.1 i = i) (hAB : A ∩ B = mp.S_M ∩ mp.S_N)
    {k : ℕ} (embB : Fin k ↪o Fin mp.l) (hB_img : B = Finset.univ.image embB)
    (act : symA → Fin mp.l → LatticePoint mp.Q mp.m)
    {α β : Type*} (f : α × β → LatticePoint mp.Q mp.m) (hf : Function.Injective f)
    (idx : symA → Fin k → α) (fixIdx : Fin k → β) (hfixIdx : Function.Injective fixIdx)
    (P : symA → MvPolynomial (LatticePoint mp.Q mp.m) K)
    (hP_eq : ∀ s : symA, P s = (Equiv.Perm.sign s.1 : ℤ) •
      (monomial (∑ i ∈ A \ B, Finsupp.single (act s i) 1) (1 : K) *
        (Matrix.of fun i j ↦ MvPolynomial.X (f (idx s i, fixIdx j))).det))
    (hf_act : ∀ s t, f (idx s t, fixIdx t) = act s (embB t))
    (hact_out : ∀ s : symA, ∀ i ∉ A, act s i = act 1 i)
    (hidx_out : ∀ s s' : symA, ∀ t, embB t ∉ A → idx s t = idx s' t)
    (hdiff_inj : ∀ s s' : symA,
      ∑ i ∈ A \ B, Finsupp.single (act s i) 1 = ∑ i ∈ A \ B, Finsupp.single (act s' i) 1 →
      ∀ i ∈ A \ B, s.1 i = s'.1 i)
    (hA_inj : ∀ s s' : symA,
      ∑ i ∈ A, Finsupp.single (act s i) 1 = ∑ i ∈ A, Finsupp.single (act s' i) 1 → s = s')
    (hinter_eq : ∀ (s s' : symA) (a a' : Fin k), embB a ∈ A → embB a' ∈ A → idx s a = idx s' a' →
      s.1 (embB a) = s'.1 (embB a') ∧ (mp.pt (embB a)).page = (mp.pt (embB a')).page)
    {s s' : symA} (hinj : Function.Injective (idx s)) (heq : P s = P s') :
    (s⁻¹ * s').1 ∈ mp.incidSubgroup := by
  classical
  rw [mem_incidSubgroup_iff]
  rcases le_or_gt k 1 with hk1 | hk2
  · have hsub : Subsingleton (Fin k) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hexp (r : symA) : P r = (Equiv.Perm.sign r.1 : ℤ) •
        monomial ((∑ i ∈ A \ B, Finsupp.single (act r i) 1) +
          ∑ t : Fin k, Finsupp.single (act r (embB t)) 1) (1 : K) := by
      rw [hP_eq r, Matrix.det_apply]
      have hsum1 : ∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π •
          ∏ i : Fin k, (Matrix.of fun x y ↦ (MvPolynomial.X (f (idx r x, fixIdx y)) :
            MvPolynomial (LatticePoint mp.Q mp.m) K)) (π i) i =
          ∏ t : Fin k, MvPolynomial.X (act r (embB t)) := by
        rw [Finset.sum_eq_single 1]
        · simp [hf_act]
        · intro π _ hne; exact (hne (Subsingleton.elim π 1)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      have hp1 : ∏ t : Fin k, (MvPolynomial.X (act r (embB t)) :
          MvPolynomial (LatticePoint mp.Q mp.m) K) =
          monomial (∑ t : Fin k, Finsupp.single (act r (embB t)) 1) (1 : K) := by
        rw [monomial_sum_one]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [hsum1, hp1, monomial_mul_monomial, mul_one]
    have hsupp_eq :
        (∑ i ∈ A \ B, Finsupp.single (act s i) 1) + ∑ t : Fin k, Finsupp.single (act s (embB t)) 1 =
        (∑ i ∈ A \ B, Finsupp.single (act s' i) 1) +
          ∑ t : Fin k, Finsupp.single (act s' (embB t)) 1 := by
      have hmem : (∑ i ∈ A \ B, Finsupp.single (act s i) 1) +
          ∑ t : Fin k, Finsupp.single (act s (embB t)) 1 ∈ (P s').support := by
        rw [← heq, hexp s, zsmul_monomial_one, mem_support_iff, coeff_monomial, ite_eq_left rfl]
        exact (Units.isUnit
          (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign s.1))).ne_zero
      rw [hexp s', zsmul_monomial_one] at hmem
      exact Finset.mem_singleton.mp (support_monomial_subset hmem)
    have hsplit (r : symA) :
        (∑ i ∈ A \ B, Finsupp.single (act r i) 1) + ∑ t : Fin k, Finsupp.single (act r (embB t)) 1 =
        (∑ i ∈ A, Finsupp.single (act r i) 1) + ∑ i ∈ B \ A, Finsupp.single (act 1 i) 1 := by
      have hB_eq : ∑ t : Fin k, Finsupp.single (act r (embB t)) 1 =
          ∑ i ∈ B, Finsupp.single (act r i) 1 := by
        rw [hB_img, Finset.sum_image (fun a _ b _ hab ↦ embB.injective hab)]
      have hB_split : ∑ i ∈ B, Finsupp.single (act r i) 1 =
          (∑ i ∈ B \ A, Finsupp.single (act r i) 1) + ∑ i ∈ B ∩ A, Finsupp.single (act r i) 1 := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
      have hdisj : Disjoint (A \ B) (B ∩ A) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      rw [hB_eq, hB_split, add_comm (∑ i ∈ B \ A, _), ← add_assoc, ← Finset.sum_union hdisj]
      have hU : (A \ B) ∪ (B ∩ A) = A := by
        ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [hU]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hact_out r i (Finset.mem_sdiff.mp hi).2]
    rw [hsplit s, hsplit s'] at hsupp_eq
    rw [hA_inj s s' (add_right_cancel hsupp_eq), inv_mul_cancel]; exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  · have hPeq := heq; rw [hP_eq s, hP_eq s'] at hPeq
    obtain ⟨hm_eq, hinj', hrange⟩ := monomial_mul_det_eq_inv hf hk2 hinj hfixIdx hPeq
    have hdiff := hdiff_inj s s' hm_eq
    let U₀ : Set (Fin k) := { t | embB t ∉ A }; let U₁ : Set (Fin k) := { t | embB t ∈ A }
    have him₀ : idx s '' U₀ = idx s' '' U₀ := by
      ext y; exact ⟨fun ⟨t, ht, he⟩ ↦ ⟨t, ht, hidx_out s s' t ht ▸ he⟩,
        fun ⟨t, ht, he⟩ ↦ ⟨t, ht, (hidx_out s s' t ht).symm ▸ he⟩⟩
    have him₁ : idx s '' U₁ = idx s' '' U₁ := by
      ext x; have hdisj (r : symA) (hr : Function.Injective (idx r)) :
          x ∈ idx r '' U₁ ↔ x ∈ Set.range (idx r) ∧ x ∉ idx r '' U₀ :=
        ⟨fun ⟨t, ht, he⟩ ↦ ⟨⟨t, he⟩, fun ⟨t', ht', he'⟩ ↦ ht' (hr (he'.trans he.symm) ▸ ht)⟩,
         fun ⟨⟨t, he⟩, hnot⟩ ↦ ⟨t, by by_contra ht; exact hnot ⟨t, ht, he⟩, he⟩⟩
      rw [hdisj s hinj, hdisj s' hinj', hrange, him₀]
    have hfix_out : ∀ i, i ∉ mp.S_M ∩ mp.S_N → (s⁻¹ * s').1 i = i := fun i hi ↦ by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
      have hss' : s.1 i = s'.1 i := if hiA : i ∈ A then
        hdiff i (Finset.mem_sdiff.mpr ⟨hiA, fun h ↦ hi (hAB ▸ Finset.mem_inter.mpr ⟨hiA, h⟩)⟩)
        else by rw [h_out s i hiA, h_out s' i hiA]
      rw [← hss']; exact Equiv.symm_apply_apply s.1 i
    refine ⟨hfix_out, fun i ↦ ?_⟩
    by_cases hi : i ∈ mp.S_M ∩ mp.S_N
    · have hiAB : i ∈ A ∩ B := hAB.symm ▸ hi
      have hm := (Finset.mem_inter.mp hiAB).2
      rw [hB_img, Finset.mem_image] at hm; obtain ⟨a', -, rfl⟩ := hm
      obtain ⟨a, haA, ha_eq⟩ := (him₁ ▸ ⟨a', (Finset.mem_inter.mp hiAB).1, rfl⟩ :
        idx s' a' ∈ idx s '' U₁)
      obtain ⟨hs_eq, hpage⟩ := hinter_eq s s' a a' haA (Finset.mem_inter.mp hiAB).1 ha_eq
      have hinv : (s⁻¹ * s').1 (embB a') = embB a := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, ← hs_eq]
        exact Equiv.symm_apply_apply s.1 (embB a)
      rw [hinv, hpage]
    · rw [hfix_out i hi]

/-- Converse of coset invariance for `P_{σ, ·}`: if `P_{σ, ·}` is a non-trivial pseudominor and
`P_{σ, ·} = P_{σ', ·}`, then `σ` and `σ'` lie in the same left coset of `incidSubgroupM`. -/
theorem leftRel_of_P_row_eq (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    {σ σ' : mp.symM} (hinj : Function.Injective (mp.rowsSigma σ))
    (heq : mp.P_row K σ = mp.P_row K σ') : (σ : mp.symM ⧸ mp.incidSubgroupM) = σ' := by
  rw [QuotientGroup.eq]; change (σ⁻¹ * σ').1 ∈ mp.incidSubgroup
  have hB_img : mp.S_N = Finset.univ.image mp.embN := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embN_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embN_mem t⟩
  have hs_out : ∀ s : mp.symM, ∀ i ∉ mp.S_M, s.1 i = i := fun s i hi ↦ (s.2 : _) i hi
  have hexp_inj {C : Finset (Fin mp.l)} (hC : C ⊆ mp.S_M) {s s' : mp.symM}
      (hm : ∑ k ∈ C, Finsupp.single (mp.actPt s 1 k) 1 =
        ∑ k ∈ C, Finsupp.single (mp.actPt s' 1 k) 1) {k : Fin mp.l} (hk : k ∈ C) : s.1 k = s'.1 k :=
    outside_exp_eq_aux hC (fun s i ↦ mp.actPt s 1 i)
      (fun _ _ i j hi hj ha ↦ (mp.page_col_injOn_S_M hi hj
        (by simpa [actPt_page] using (congrArg LatticePoint.page ha).symm)
        (by simpa using (congrArg (fun x ↦ x.col.val) ha).symm)))
      (fun s s' i hi ha ↦ mp.row_injOn_S_M (mp.symM_mem_S_M s hi) (mp.symM_mem_S_M s' hi)
        (by simpa using (congrArg (fun x ↦ x.row.val) ha).symm)) hm hk
  refine equalP_core mp.symM hs_out rfl mp.embN hB_img (fun s i ↦ mp.actPt s 1 i)
    (phi mp.Q mp.m mp.γ₂) (phi_injective mp.Q mp.m mp.γ₂) mp.rowsSigma mp.colsN mp.hcolsN.injective
    (mp.P_row K) ?_ (fun s t ↦ mp.phi_rowsSigma_colsN s t)
    (fun s i hi ↦ LatticePoint.ext_val rfl
      (by rw [actPt_row_val, actPt_row_val, hs_out s i hi, OneMemClass.coe_one,
        Equiv.Perm.one_apply]) rfl)
    (fun s s' t ht ↦ by
      rw [rowsSigma_eq_iff, mp.phi_rowsSigma_colsN s' t]
      exact LatticePoint.ext_val rfl
        (by rw [actPt_row_val, actPt_row_val, hs_out s _ ht, hs_out s' _ ht]) rfl)
    (fun _ _ hm _ hk ↦ hexp_inj Finset.sdiff_subset hm hk)
    (fun s s' hm ↦ Subtype.ext <| Equiv.Perm.ext fun i ↦
      if hi : i ∈ mp.S_M then hexp_inj Finset.Subset.rfl hm hi
      else by rw [hs_out s i hi, hs_out s' i hi])
    (fun s s' a a' ha ha' he ↦ ?_) hinj heq
  · intro s; rw [mp.P_row_eq K s, pseudoMinor_eq_det, monomial_sum_one]; congr 2
  · have h1 := mp.phi_rowsSigma_colsN s a; have h2 := mp.phi_rowsSigma_colsN s' a'
    rw [he] at h1
    rw [phi_source mp.Q mp.m mp.hγ₂] at h1 h2
    have hpage : (mp.pt (mp.embN a)).page = (mp.pt (mp.embN a')).page := by
      have hp1 := congrArg LatticePoint.page h1; have hp2 := congrArg LatticePoint.page h2
      rw [phiSource_page] at hp1 hp2; exact (by simpa using hp1.symm.trans hp2)
    have hrow : (mp.pt (s.1 (mp.embN a))).row.val = (mp.pt (s'.1 (mp.embN a'))).row.val := by
      have hr1 := congrArg (fun x ↦ x.row.val) h1; have hr2 := congrArg (fun x ↦ x.row.val) h2
      rw [phiSource_row_val] at hr1 hr2; exact (by simpa using hr1.symm.trans hr2)
    exact ⟨mp.row_injOn_S_M (mp.symM_mem_S_M s ha) (mp.symM_mem_S_M s' ha') hrow, hpage⟩

/-- Characterization of `P_{σ, ·} = P_{σ', ·}` for non-trivial pseudominors. -/
theorem P_row_eq_iff (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    {σ σ' : mp.symM} (hinj : Function.Injective (mp.rowsSigma σ)) :
    mp.P_row K σ = mp.P_row K σ' ↔ (σ : mp.symM ⧸ mp.incidSubgroupM) = σ' :=
  ⟨mp.leftRel_of_P_row_eq K hinj, mp.P_row_eq_of_leftRel K⟩

/-- Converse of coset invariance for `P_{·, τ}`: if `P_{·, τ}` is a non-trivial pseudominor and
`P_{·, τ} = P_{·, τ'}`, then `τ` and `τ'` lie in the same left coset of `incidSubgroupN`. -/
theorem leftRel_of_P_col_eq (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    {τ τ' : mp.symN} (hinj : Function.Injective (mp.colsTau τ))
    (heq : mp.P_col K τ = mp.P_col K τ') : (τ : mp.symN ⧸ mp.incidSubgroupN) = τ' := by
  rw [QuotientGroup.eq]; change (τ⁻¹ * τ').1 ∈ mp.incidSubgroup
  have hA_img : mp.S_M = Finset.univ.image mp.embM := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embM_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embM_mem t⟩
  let f' : ColIdx mp.Q mp.m mp.γ₁ × RowIdx mp.Q mp.m mp.γ₁ → LatticePoint mp.Q mp.m :=
    fun p ↦ phi mp.Q mp.m mp.γ₁ (p.2, p.1)
  have hf' : Function.Injective f' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    let hp := Prod.ext_iff.mp (phi_injective mp.Q mp.m mp.γ₁ h); Prod.ext hp.2 hp.1
  have hs_out : ∀ s : mp.symN, ∀ i ∉ mp.S_N, s.1 i = i := fun s i hi ↦ (s.2 : _) i hi
  have hexp_inj {C : Finset (Fin mp.l)} (hC : C ⊆ mp.S_N) {s s' : mp.symN}
      (hm : ∑ k ∈ C, Finsupp.single (mp.actPt 1 s k) 1 =
        ∑ k ∈ C, Finsupp.single (mp.actPt 1 s' k) 1) {k : Fin mp.l} (hk : k ∈ C) : s.1 k = s'.1 k :=
    outside_exp_eq_aux hC (fun s i ↦ mp.actPt 1 s i)
      (fun _ _ i j hi hj ha ↦ (mp.page_row_injOn_S_N hi hj
        (by simpa [actPt_page] using (congrArg LatticePoint.page ha).symm)
        (by simpa using (congrArg (fun x ↦ x.row.val) ha).symm)))
      (fun s s' i hi ha ↦ mp.col_injOn_S_N (mp.symN_mem_S_N s hi) (mp.symN_mem_S_N s' hi)
        (by simpa using (congrArg (fun x ↦ x.col.val) ha).symm)) hm hk
  refine equalP_core mp.symN hs_out (Finset.inter_comm _ _) mp.embM hA_img
    (fun s i ↦ mp.actPt 1 s i) f' hf' mp.colsTau mp.rowsM mp.hrowsM.injective (mp.P_col K) ?_
    (fun s t ↦ mp.phi_rowsM_colsTau s t)
    (fun s i hi ↦ LatticePoint.ext_val rfl rfl
      (by rw [actPt_col_val, actPt_col_val, hs_out s i hi, OneMemClass.coe_one,
        Equiv.Perm.one_apply]))
    (fun s s' t ht ↦ by
      rw [colsTau_eq_iff, mp.phi_rowsM_colsTau s' t]
      exact LatticePoint.ext_val rfl rfl
        (by rw [actPt_col_val, actPt_col_val, hs_out s _ ht, hs_out s' _ ht]))
    (fun _ _ hm _ hk ↦ hexp_inj Finset.sdiff_subset hm hk)
    (fun s s' hm ↦ Subtype.ext <| Equiv.Perm.ext fun i ↦
      if hi : i ∈ mp.S_N then hexp_inj Finset.Subset.rfl hm hi
      else by rw [hs_out s i hi, hs_out s' i hi])
    (fun s s' a a' ha ha' he ↦ ?_) hinj heq
  · intro s; rw [mp.P_col_eq K s, pseudoMinor_eq_det, ← Matrix.det_transpose, monomial_sum_one]
    congr 2
  · have h1 := mp.phi_rowsM_colsTau s a; have h2 := mp.phi_rowsM_colsTau s' a'
    rw [he] at h1
    rw [phi_sink mp.Q mp.m mp.hγ₁] at h1 h2
    have hpage : (mp.pt (mp.embM a)).page = (mp.pt (mp.embM a')).page := by
      have hp1 := congrArg LatticePoint.page h1; have hp2 := congrArg LatticePoint.page h2
      rw [phiSink_page] at hp1 hp2; exact (by simpa using hp1.symm.trans hp2)
    have hcol : (mp.pt (s.1 (mp.embM a))).col.val = (mp.pt (s'.1 (mp.embM a'))).col.val := by
      have hc1 := congrArg (fun x ↦ x.col.val) h1; have hc2 := congrArg (fun x ↦ x.col.val) h2
      rw [phiSink_col_val] at hc1 hc2; exact (by simpa using hc1.symm.trans hc2)
    exact ⟨mp.col_injOn_S_N (mp.symN_mem_S_N s ha) (mp.symN_mem_S_N s' ha') hcol, hpage⟩

/-- Characterization of `P_{·, τ} = P_{·, τ'}` for non-trivial pseudominors. -/
theorem P_col_eq_iff (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    {τ τ' : mp.symN} (hinj : Function.Injective (mp.colsTau τ)) :
    mp.P_col K τ = mp.P_col K τ' ↔ (τ : mp.symN ⧸ mp.incidSubgroupN) = τ' :=
  ⟨mp.leftRel_of_P_col_eq K hinj, mp.P_col_eq_of_leftRel K⟩

/-! ### 6. Quotient decomposition `P(M, N)` and `S(M, N) = P(M, N)` -/

/-- Well-defined lift `P_{\overline{σ}, ·}` of `P_{σ, ·}` to `Sym(S_M) / ∏ Sym(I_j)`. -/
noncomputable def P_rowQuot (mp : MinorPair) (K : Type*) [CommRing K]
    (c : mp.symM ⧸ mp.incidSubgroupM) : MvPolynomial (LatticePoint mp.Q mp.m) K :=
  Quotient.liftOn' c (mp.P_row K) fun _ _ hrel ↦
    mp.P_row_eq_of_leftRel K (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hrel))

/-- Well-defined lift `P_{·, \overline{τ}}` of `P_{·, τ}` to `Sym(S_N) / ∏ Sym(I_j)`. -/
noncomputable def P_colQuot (mp : MinorPair) (K : Type*) [CommRing K]
    (c : mp.symN ⧸ mp.incidSubgroupN) : MvPolynomial (LatticePoint mp.Q mp.m) K :=
  Quotient.liftOn' c (mp.P_col K) fun _ _ hrel ↦
    mp.P_col_eq_of_leftRel K (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hrel))

@[simp] theorem P_rowQuot_mk (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) :
    mp.P_rowQuot K (QuotientGroup.mk σ) = mp.P_row K σ := rfl
@[simp] theorem P_colQuot_mk (mp : MinorPair) (K : Type*) [CommRing K] (τ : mp.symN) :
    mp.P_colQuot K (QuotientGroup.mk τ) = mp.P_col K τ := rfl
theorem map_P_rowQuot {mp : MinorPair} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : mp.symM ⧸ mp.incidSubgroupM) :
    MvPolynomial.map φ (mp.P_rowQuot R c) = mp.P_rowQuot S c := by
  induction c using QuotientGroup.induction_on with | H σ => simp [mp.map_P_row φ σ]
theorem map_P_colQuot {mp : MinorPair} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : mp.symN ⧸ mp.incidSubgroupN) :
    MvPolynomial.map φ (mp.P_colQuot R c) = mp.P_colQuot S c := by
  induction c using QuotientGroup.induction_on with | H τ => simp [mp.map_P_col φ τ]

theorem P_rowQuot_eq_zero_or_monomial_mul_minor (mp : MinorPair) (K : Type*) [CommRing K]
    (c : mp.symM ⧸ mp.incidSubgroupM) : mp.P_rowQuot K c = 0 ∨
      ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (ε : ℤˣ) (P : MvPolynomial (LatticePoint mp.Q mp.m) K),
        P ∈ minorSet mp.Q mp.m K mp.γ₂ mp.v ∧ mp.P_rowQuot K c = monomial α (ε : K) * P := by
  induction c using QuotientGroup.induction_on with
  | H σ => simpa using mp.P_row_eq_zero_or_monomial_mul_minor K σ

theorem P_colQuot_eq_zero_or_monomial_mul_minor (mp : MinorPair) (K : Type*) [CommRing K]
    (c : mp.symN ⧸ mp.incidSubgroupN) : mp.P_colQuot K c = 0 ∨
      ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (ε : ℤˣ) (P : MvPolynomial (LatticePoint mp.Q mp.m) K),
        P ∈ minorSet mp.Q mp.m K mp.γ₁ mp.u ∧ mp.P_colQuot K c = monomial α (ε : K) * P := by
  induction c using QuotientGroup.induction_on with
  | H τ => simpa using mp.P_col_eq_zero_or_monomial_mul_minor K τ

/-- Polynomial `P(M, N) = ∑_{\overline{σ} ≠ \overline{1}} P_{\overline{σ}, ·} -
∑_{\overline{τ} ≠ \overline{1}} P_{·, \overline{τ}}`. -/
noncomputable def P_MN (mp : MinorPair) (K : Type*) [CommRing K] :
    MvPolynomial (LatticePoint mp.Q mp.m) K :=
  (∑ c : mp.symM ⧸ mp.incidSubgroupM, if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot K c) -
    (∑ c : mp.symN ⧸ mp.incidSubgroupN, if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot K c)

theorem map_P_MN {mp : MinorPair} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (mp.P_MN R) = mp.P_MN S := by
  simp only [P_MN, map_sub, map_sum, apply_ite (MvPolynomial.map φ), map_zero,
    mp.map_P_rowQuot φ, mp.map_P_colQuot φ]

private theorem sum_quot_nsmul {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    [DecidableRel (QuotientGroup.leftRel H).r] {R : Type*} [AddCommMonoid R] (f : G ⧸ H → R) :
    ∑ g : G, f (QuotientGroup.mk g) = Fintype.card H • ∑ c : G ⧸ H, f c := by
  rw [Fintype.sum_equiv (Subgroup.groupEquivQuotientProdSubgroup (s := H))
    (fun g ↦ f (QuotientGroup.mk g)) (fun p ↦ f p.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.smul_sum]

private theorem split_quot_sum {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (a₀ : α) (f : α → R) : ∑ a : α, f a = f a₀ + ∑ a : α, if a = a₀ then 0 else f a := by
  have h : ∑ a : α, f a = ∑ a : α, ((if a = a₀ then f a₀ else 0) + if a = a₀ then 0 else f a) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a = a₀ <;> simp [ha]
  rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- Over any commutative ring `K`, `S(M, N) = P(M, N)`. -/
theorem sPolynomial_minorM_minorN_eq_P_MN (mp : MinorPair) (K : Type*) [CommRing K] :
    (lexOrder mp.ord).sPolynomial (mp.minorM K) (mp.minorN K) = mp.P_MN K := by
  have hZ : mp.P_col ℤ 1 - mp.P_row ℤ 1 = mp.P_MN ℤ := by
    have hdouble : Fintype.card mp.incidSubgroup •
          ∑ c : mp.symM ⧸ mp.incidSubgroupM, mp.P_rowQuot ℤ c =
        Fintype.card mp.incidSubgroup •
          ∑ c : mp.symN ⧸ mp.incidSubgroupN, mp.P_colQuot ℤ c := by
      have h1 := sum_quot_nsmul mp.incidSubgroupM (mp.P_rowQuot ℤ)
      have h2 := sum_quot_nsmul mp.incidSubgroupN (mp.P_colQuot ℤ)
      rw [mp.card_incidSubgroupM] at h1; rw [mp.card_incidSubgroupN] at h2
      rw [← h1, ← h2]; exact mp.sum_P_row_eq_sum_P_col ℤ
    have hcard_pos : 0 < (Fintype.card mp.incidSubgroup : ℤ) :=
      Int.natCast_pos.mpr (@Fintype.card_pos mp.incidSubgroup _ ⟨1, mp.incidSubgroup.one_mem⟩)
    have hquot : ∑ c : mp.symM ⧸ mp.incidSubgroupM, mp.P_rowQuot ℤ c =
        ∑ c : mp.symN ⧸ mp.incidSubgroupN, mp.P_colQuot ℤ c := by
      ext e; have hc := congrArg (fun f : MvPolynomial (LatticePoint mp.Q mp.m) ℤ ↦ f.coeff e)
        hdouble
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, nsmul_eq_mul, nsmul_eq_mul] at hc
      exact mul_left_cancel₀ hcard_pos.ne' hc
    rw [split_quot_sum (QuotientGroup.mk 1) (mp.P_rowQuot ℤ),
      split_quot_sum (QuotientGroup.mk 1) (mp.P_colQuot ℤ), P_rowQuot_mk, P_colQuot_mk] at hquot
    rw [P_MN]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      calc mp.P_col ℤ 1 + ∑ c, (if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot ℤ c)
          = mp.P_row ℤ 1 + ∑ c, (if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot ℤ c) :=
            hquot.symm
        _ = (∑ c, if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot ℤ c) + mp.P_row ℤ 1 :=
            add_comm _ _)
  have hK := congrArg (MvPolynomial.map (Int.castRingHom K)) hZ
  rw [map_sub, mp.map_P_col (Int.castRingHom K) 1, mp.map_P_row (Int.castRingHom K) 1,
    mp.map_P_MN (Int.castRingHom K)] at hK
  rw [← mp.P_col_one_sub_P_row_one K, hK]

/-- Condition that `P(M, N)` has sufficiently small leading terms: every nonzero quotient term
`P_{\overline{σ}, ·}` (`\overline{σ} ≠ 1`) and `P_{·, \overline{τ}}` (`\overline{τ} ≠ 1`) has
leading exponent strictly below `lcmExp` under `lexOrder ord`. -/
def HasSufficientlySmallLeadingTerms (mp : MinorPair) (K : Type*) [CommRing K] : Prop :=
  (∀ c : mp.symM ⧸ mp.incidSubgroupM, c ≠ QuotientGroup.mk 1 → mp.P_rowQuot K c ≠ 0 →
      (lexOrder mp.ord).degree (mp.P_rowQuot K c) ≺[lexOrder mp.ord] mp.lcmExp) ∧
    (∀ c : mp.symN ⧸ mp.incidSubgroupN, c ≠ QuotientGroup.mk 1 → mp.P_colQuot K c ≠ 0 →
      (lexOrder mp.ord).degree (mp.P_colQuot K c) ≺[lexOrder mp.ord] mp.lcmExp)

private theorem exists_decomp_of_or {σ R : Type*} [CommRing R] {G : Set (MvPolynomial σ R)}
    {g0 : MvPolynomial σ R} (hg0 : g0 ∈ G) {f : MvPolynomial σ R}
    (hf : f = 0 ∨ ∃ (α : σ →₀ ℕ) (ε : ℤˣ) (P : MvPolynomial σ R),
      P ∈ G ∧ f = monomial α (ε : R) * P) :
    ∃ (α : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R), P ∈ G ∧ f = monomial α c * P := by
  rcases hf with rfl | ⟨α, ε, P, hPG, rfl⟩
  · exact ⟨0, 0, g0, hg0, by simp⟩
  · exact ⟨α, (ε : R), P, hPG, rfl⟩

/-- When `P(M, N)` has sufficiently small leading terms over a nontrivial commutative ring `K`,
`M` and `N` are connected by a one-step S-polynomial chain in `D_u(A_{γ₁}) ∪ D_v(A_{γ₂})`. -/
theorem hasSPolynomialChain_of_hasSufficientlySmallLeadingTerms (mp : MinorPair)
    (K : Type*) [CommRing K] [Nontrivial K] (hsmall : mp.HasSufficientlySmallLeadingTerms K) :
    (lexOrder mp.ord).HasSPolynomialChain
      (minorSet mp.Q mp.m K mp.γ₁ mp.u ∪ minorSet mp.Q mp.m K mp.γ₂ mp.v)
      (mp.minorM K) (mp.minorN K) := by
  classical
  let G := minorSet mp.Q mp.m K mp.γ₁ mp.u ∪ minorSet mp.Q mp.m K mp.γ₂ mp.v
  let ι := (mp.symM ⧸ mp.incidSubgroupM) ⊕ (mp.symN ⧸ mp.incidSubgroupN)
  let f : ι → MvPolynomial (LatticePoint mp.Q mp.m) K := Sum.elim
    (fun c ↦ if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot K c)
    (fun c ↦ -(if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot K c))
  have hf_dec : ∀ x : ι, ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (c : K)
      (P : MvPolynomial (LatticePoint mp.Q mp.m) K), P ∈ G ∧ f x = monomial α c * P := by
    rintro (x | x)
    · refine exists_decomp_of_or (Or.inr (mp.minorN_mem_minorSet K)) ?_
      by_cases hx : x = QuotientGroup.mk 1
      · exact Or.inl (by simp [f, hx])
      · simp only [f, Sum.elim_inl, ite_eq_right hx]
        rcases mp.P_rowQuot_eq_zero_or_monomial_mul_minor K x with h0 | ⟨α, ε, P, hP, hEq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨α, ε, P, Or.inr hP, hEq⟩
    · refine exists_decomp_of_or (Or.inl (mp.minorM_mem_minorSet K)) ?_
      by_cases hx : x = QuotientGroup.mk 1
      · exact Or.inl (by simp [f, hx])
      · simp only [f, Sum.elim_inr, ite_eq_right hx]
        rcases mp.P_colQuot_eq_zero_or_monomial_mul_minor K x with h0 | ⟨α, ε, P, hP, hEq⟩
        · exact Or.inl (by simp [h0])
        · refine Or.inr ⟨α, -ε, P, Or.inl hP, ?_⟩
          rw [hEq, ← neg_mul]; simp [Units.val_neg]
  refine MonomialOrder.HasSPolynomialChain.of_sPolynomial_eq_sum
    (Or.inl (mp.minorM_mem_minorSet K)) (mp.minorM_ne_zero K)
    (Or.inr (mp.minorN_mem_minorSet K)) (mp.minorN_ne_zero K) Finset.univ
    (fun x ↦ (hf_dec x).choose_spec.choose) (fun x ↦ (hf_dec x).choose)
    (fun x ↦ (hf_dec x).choose_spec.choose_spec.choose) ?_
    (fun x _ ↦ (hf_dec x).choose_spec.choose_spec.choose_spec.1) ?_
  · rw [mp.sPolynomial_minorM_minorN_eq_P_MN K, P_MN, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (hf_dec (Sum.inl x)).choose_spec.choose_spec.choose_spec.2
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (hf_dec (Sum.inr x)).choose_spec.choose_spec.choose_spec.2
  · intro x _ hne; rw [← (hf_dec x).choose_spec.choose_spec.choose_spec.2] at hne ⊢
    rcases x with x | x
    · by_cases hx : x = QuotientGroup.mk 1
      · simp [f, hx] at hne
      · simp only [f, Sum.elim_inl, ite_eq_right hx] at hne ⊢
        rw [mp.degree_minorM_sup_degree_minorN K]; exact hsmall.1 x hx hne
    · by_cases hx : x = QuotientGroup.mk 1
      · simp [f, hx] at hne
      · simp only [f, Sum.elim_inr, ite_eq_right hx] at hne ⊢
        rw [MonomialOrder.degree_neg, mp.degree_minorM_sup_degree_minorN K]
        exact hsmall.2 x hx (neg_ne_zero.mp hne)

end MinorPair

/-! ### 7. Concrete non-degenerate examples -/

/-- The key `3 × 3` S-polynomial pair `M = |x_{10} x_{12}; x_{20} x_{22}|`,
`N = |x_{01} x_{02}; x_{21} x_{22}|` (0-indexed) as an instance of `MinorPair`. -/
def example1Pair : MinorPair where
  Q := singleArrowQuiver; m := singleArrowDim
  ord := canonicalOrder singleArrowQuiver singleArrowDim
  hord := isConsistentOrder_canonicalOrder singleArrowQuiver singleArrowDim
  γ₁ := ⟨0, by decide⟩; hγ₁ := by decide
  γ₂ := ⟨1, by decide⟩; hγ₂ := by decide
  u := 2
  rowsM := fun i ↦ ((rowIdxSinkIso singleArrowQuiver singleArrowDim (γ := ⟨0, by decide⟩)
    (by decide)).symm : Fin (singleArrowDim ⟨0, by decide⟩) → _)
      (if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  hrowsM := fun a b hab ↦ (rowIdxSinkIso singleArrowQuiver singleArrowDim (γ := ⟨0, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide)
  colsM := fun i ↦ ((colIdxSinkIso singleArrowQuiver singleArrowDim (γ := ⟨0, by decide⟩)
    (by decide)).symm : SinkColIdx singleArrowQuiver singleArrowDim ⟨0, by decide⟩ → _)
      ⟨⟨0, by decide⟩, if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩⟩
  hcolsM := fun a b hab ↦ (colIdxSinkIso singleArrowQuiver singleArrowDim (γ := ⟨0, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) |
          (rw [SinkColIdx.lt_iff]; right; exact ⟨rfl, by decide⟩))
  v := 2
  rowsN := fun i ↦ ((rowIdxSourceIso singleArrowQuiver singleArrowDim (γ := ⟨1, by decide⟩)
    (by decide)).symm : SourceRowIdx singleArrowQuiver singleArrowDim ⟨1, by decide⟩ → _)
      ⟨⟨0, by decide⟩, if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩⟩
  hrowsN := fun a b hab ↦ (rowIdxSourceIso singleArrowQuiver singleArrowDim (γ := ⟨1, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) |
          (rw [SourceRowIdx.lt_iff]; right; exact ⟨rfl, by decide⟩))
  colsN := fun i ↦ ((colIdxSourceIso singleArrowQuiver singleArrowDim (γ := ⟨1, by decide⟩)
    (by decide)).symm : Fin (singleArrowDim ⟨1, by decide⟩) → _)
      (if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  hcolsN := fun a b hab ↦ (colIdxSourceIso singleArrowQuiver singleArrowDim (γ := ⟨1, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide)

private theorem inArrows_singleArrow_zero :
    inArrows singleArrowQuiver ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (inArrows singleArrowQuiver ⟨0, by decide⟩ ⟨0, by decide⟩).isLt)

private theorem outArrows_singleArrow_zero :
    outArrows singleArrowQuiver ⟨1, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (outArrows singleArrowQuiver ⟨1, by decide⟩ ⟨0, by decide⟩).isLt)

theorem example1Pair_l_eq : example1Pair.l = 3 := by
  have hptM0 : phi singleArrowQuiver singleArrowDim ⟨0, by decide⟩
      (example1Pair.rowsM (⟨0, by decide⟩ : Fin 2),
        example1Pair.colsM (⟨0, by decide⟩ : Fin 2)) = ex1Pt 1 0 := by
    dsimp only [example1Pair]
    rw [phi_sink singleArrowQuiver singleArrowDim (by decide)]
    refine LatticePoint.ext_val ?_ ?_ ?_
    · rw [phiSink_page, OrderIso.apply_symm_apply]; exact inArrows_singleArrow_zero
    · rw [phiSink_row_val, OrderIso.apply_symm_apply]; rfl
    · rw [phiSink_col_val, OrderIso.apply_symm_apply]; rfl
  have hptM1 : phi singleArrowQuiver singleArrowDim ⟨0, by decide⟩
      (example1Pair.rowsM (⟨1, by decide⟩ : Fin 2),
        example1Pair.colsM (⟨1, by decide⟩ : Fin 2)) = ex1Pt 2 2 := by
    dsimp only [example1Pair]
    rw [phi_sink singleArrowQuiver singleArrowDim (by decide)]
    refine LatticePoint.ext_val ?_ ?_ ?_
    · rw [phiSink_page, OrderIso.apply_symm_apply]; exact inArrows_singleArrow_zero
    · rw [phiSink_row_val, OrderIso.apply_symm_apply]; rfl
    · rw [phiSink_col_val, OrderIso.apply_symm_apply]; rfl
  have hptN0 : phi singleArrowQuiver singleArrowDim ⟨1, by decide⟩
      (example1Pair.rowsN (⟨0, by decide⟩ : Fin 2),
        example1Pair.colsN (⟨0, by decide⟩ : Fin 2)) = ex1Pt 0 1 := by
    dsimp only [example1Pair]
    rw [phi_source singleArrowQuiver singleArrowDim (by decide)]
    refine LatticePoint.ext_val ?_ ?_ ?_
    · rw [phiSource_page, OrderIso.apply_symm_apply]; exact outArrows_singleArrow_zero
    · rw [phiSource_row_val, OrderIso.apply_symm_apply]; rfl
    · rw [phiSource_col_val, OrderIso.apply_symm_apply]; rfl
  have hptN1 : phi singleArrowQuiver singleArrowDim ⟨1, by decide⟩
      (example1Pair.rowsN (⟨1, by decide⟩ : Fin 2),
        example1Pair.colsN (⟨1, by decide⟩ : Fin 2)) = ex1Pt 2 2 := by
    dsimp only [example1Pair]
    rw [phi_source singleArrowQuiver singleArrowDim (by decide)]
    refine LatticePoint.ext_val ?_ ?_ ?_
    · rw [phiSource_page, OrderIso.apply_symm_apply]; exact outArrows_singleArrow_zero
    · rw [phiSource_row_val, OrderIso.apply_symm_apply]; rfl
    · rw [phiSource_col_val, OrderIso.apply_symm_apply]; rfl
  rw [MinorPair.l_def, MinorPair.ptsL_def, MinorPair.ptsM_def, MinorPair.ptsN_def]
  have hL :
      (Finset.univ.image (fun i : Fin 2 ↦ phi singleArrowQuiver singleArrowDim ⟨0, by decide⟩
          (example1Pair.rowsM i, example1Pair.colsM i)) ∪
        Finset.univ.image (fun j : Fin 2 ↦ phi singleArrowQuiver singleArrowDim ⟨1, by decide⟩
          (example1Pair.rowsN j, example1Pair.colsN j)) :
        Finset (LatticePoint singleArrowQuiver singleArrowDim)) =
      {ex1Pt 0 1, ex1Pt 1 0, ex1Pt 2 2} := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases i
        · exact Or.inr (Or.inl hptM0)
        · exact Or.inr (Or.inr hptM1)
      · fin_cases j
        · exact Or.inl hptN0
        · exact Or.inr (Or.inr hptN1)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨⟨0, by decide⟩, hptN0⟩
      · exact Or.inl ⟨⟨0, by decide⟩, hptM0⟩
      · exact Or.inl ⟨⟨1, by decide⟩, hptM1⟩
  change Finset.card (Finset.univ.image (fun i : Fin 2 ↦
      phi singleArrowQuiver singleArrowDim ⟨0, by decide⟩
        (example1Pair.rowsM i, example1Pair.colsM i)) ∪
    Finset.univ.image (fun j : Fin 2 ↦
      phi singleArrowQuiver singleArrowDim ⟨1, by decide⟩
        (example1Pair.rowsN j, example1Pair.colsN j))) = 3
  rw [hL, Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

theorem example1Pair_sPolynomial_eq_P_MN (K : Type*) [CommRing K] :
    (lexOrder example1Pair.ord).sPolynomial
        (example1Pair.minorM K) (example1Pair.minorN K) = example1Pair.P_MN K :=
  example1Pair.sPolynomial_minorM_minorN_eq_P_MN K

private theorem fourVertexDim_src (k : Fin fourVertexQuiver.numArrows) :
    fourVertexDim (fourVertexQuiver.src k) = 4 := by
  fin_cases k <;> decide

private theorem fourVertexDim_tgt (k : Fin fourVertexQuiver.numArrows) :
    fourVertexDim (fourVertexQuiver.tgt k) = 3 := by
  fin_cases k <;> decide

/-- Multi-vertex, multi-arrow `MinorPair` witness on `fourVertexQuiver` with `m = (4, 4, 3, 3)`,
sink `γ₁ = 2`, source `γ₂ = 0`, and `2 × 2` minors sharing two incidences on pages `0` and `1`. -/
def fourVertexExamplePair : MinorPair where
  Q := fourVertexQuiver; m := fourVertexDim
  ord := canonicalOrder fourVertexQuiver fourVertexDim
  hord := isConsistentOrder_canonicalOrder fourVertexQuiver fourVertexDim
  γ₁ := ⟨2, by decide⟩; hγ₁ := by decide
  γ₂ := ⟨0, by decide⟩; hγ₂ := by decide
  u := 2
  rowsM := fun i ↦ ((rowIdxSinkIso fourVertexQuiver fourVertexDim (γ := ⟨2, by decide⟩)
    (by decide)).symm : Fin (fourVertexDim ⟨2, by decide⟩) → _)
      (if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
  hrowsM := fun a b hab ↦ (rowIdxSinkIso fourVertexQuiver fourVertexDim (γ := ⟨2, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide)
  colsM := fun i ↦ ((colIdxSinkIso fourVertexQuiver fourVertexDim (γ := ⟨2, by decide⟩)
    (by decide)).symm : SinkColIdx fourVertexQuiver fourVertexDim ⟨2, by decide⟩ → _)
      (if i = 0 then ⟨⟨0, by decide⟩, ⟨0, by rw [fourVertexDim_src]; decide⟩⟩
       else ⟨⟨1, by decide⟩, ⟨1, by rw [fourVertexDim_src]; decide⟩⟩)
  hcolsM := fun a b hab ↦ (colIdxSinkIso fourVertexQuiver fourVertexDim (γ := ⟨2, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | (rw [SinkColIdx.lt_iff]; left; decide))
  v := 2
  rowsN := fun i ↦ ((rowIdxSourceIso fourVertexQuiver fourVertexDim (γ := ⟨0, by decide⟩)
    (by decide)).symm : SourceRowIdx fourVertexQuiver fourVertexDim ⟨0, by decide⟩ → _)
      (if i = 0 then ⟨⟨0, by decide⟩, ⟨0, by rw [fourVertexDim_tgt]; decide⟩⟩
       else ⟨⟨1, by decide⟩, ⟨1, by rw [fourVertexDim_tgt]; decide⟩⟩)
  hrowsN := fun a b hab ↦ (rowIdxSourceIso fourVertexQuiver fourVertexDim (γ := ⟨0, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | (rw [SourceRowIdx.lt_iff]; left; decide))
  colsN := fun i ↦ ((colIdxSourceIso fourVertexQuiver fourVertexDim (γ := ⟨0, by decide⟩)
    (by decide)).symm : Fin (fourVertexDim ⟨0, by decide⟩) → _)
      (if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
  hcolsN := fun a b hab ↦ (colIdxSourceIso fourVertexQuiver fourVertexDim (γ := ⟨0, by decide⟩)
    (by decide)).symm.strictMono (by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide)

theorem fourVertexExamplePair_sPolynomial_eq_P_MN (K : Type*) [CommRing K] :
    (lexOrder fourVertexExamplePair.ord).sPolynomial
        (fourVertexExamplePair.minorM K) (fourVertexExamplePair.minorN K) =
      fourVertexExamplePair.P_MN K :=
  fourVertexExamplePair.sPolynomial_minorM_minorN_eq_P_MN K


end Papers.arxiv_2305_01724
