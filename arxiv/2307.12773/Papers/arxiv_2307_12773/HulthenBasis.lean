module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v5), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Hamiltonians
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram
public import TauCeti.Combinatorics.PlanarMatching.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The Hulthén Bracket Basis and Symmetry Actions

This module formalizes the Hulthén bracket vectors and basis theorem on
`QuantumInformation.QubitSpace L` from Section 2 of Heson, Starr, and Thornton
(`arXiv:2307.12773v5`), indexed by `TauCeti.HalfDiagram L k` for general highest-weight sectors
and by `TauCeti.PlanarMatching L` for the spin-singlet subspace $\ker(\mathcal{C}_{\mathrm{tot}})$.

## Main declarations

* `Papers.arxiv_2307_12773.allUpKet`, `singletOp`, `singletProdOp`: all-up reference ket
  $|\uparrow\cdots\uparrow\rangle$ and pairwise singlet creation operators.
* `Papers.arxiv_2307_12773.hulthenHalfVec`, `hulthenSingletVec`, `hulthenHalfVec_apply`:
  Hulthén bracket vectors and their explicit computational-basis coordinate formula.
* `Papers.arxiv_2307_12773.totalSpinZ_hulthenHalfVec`, `totalSpinPlus_hulthenHalfVec`,
  `casimirOp_hulthenHalfVec`, `casimirOp_hulthenSingletVec`: $\mathfrak{su}(2)$ highest-weight
  and Casimir eigenvector identities.
* `Papers.arxiv_2307_12773.leadingBit`, `leadingBit_injective`,
  `linearIndependent_hulthenHalfVec`, `finrank_highestWeightSubspace`, `hulthenHalfBasis`,
  `hulthenSingletBasis`: triangular linear independence, exact dimension counts, and basis theorem.
* `Papers.arxiv_2307_12773.reflectionOp_hulthenSingletVec`,
  `translationOp_hulthenSingletVec`, `spinFlipOp_hulthenSingletVec`,
  `shiftedReflectFlipOp_hulthenSingletVec`: exact action of $\mathcal{R}$, $\mathcal{T}$,
  $\mathcal{F}$, and $\mathcal{T}\mathcal{R}\mathcal{F}$ on singlet Hulthén bracket vectors.

## Source correspondence

* Section 2 (lines 405–432): Hulthén bracket vectors $\Phi_L(\boldsymbol{\alpha},
  \boldsymbol{\beta})$ and basis of the spin-singlet subspace.
* Section 2 (lines 487–492): reflection, translation, and spin-flip action on singlet Hulthén
  bracket vectors.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

/-! ### Vacuum state and singlet-pair creation operators -/

section VacuumAndSinglet

variable {L : ℕ}

/-- The all-up computational basis ket $|\uparrow\cdots\uparrow\rangle$ on `QubitSpace L`. -/
noncomputable def allUpKet (L : ℕ) : QubitSpace L :=
  ket (fun _ ↦ false)

/-- Definitional unfolding of `allUpKet`. -/
lemma allUpKet_def (L : ℕ) : allUpKet L = ket (fun _ ↦ false) := by rfl

/-- Coordinates of `allUpKet L` in the computational basis. -/
@[simp]
lemma allUpKet_apply (x : Fin L → Bool) :
    (allUpKet L).ofLp x = if x = (fun _ ↦ false) then 1 else 0 := by
  simp [allUpKet_def, ket_apply]

/-- The all-up ket is invariant under every site permutation. -/
lemma permOp_allUpKet (σ : Equiv.Perm (Fin L)) : permOp σ (allUpKet L) = allUpKet L := by
  rw [allUpKet_def, permOp_ket]; rfl

/-- The all-up ket is annihilated by $S^+_{\mathrm{tot}}$. -/
lemma totalSpinPlus_allUpKet (L : ℕ) : totalSpinPlus L (allUpKet L) = 0 := by
  rw [totalSpinPlus_def, LinearMap.sum_apply, allUpKet_def]
  exact Finset.sum_eq_zero fun α _ ↦ by simp [spinPlus_ket]

/-- The all-up ket has $S^{(3)}_{\mathrm{tot}}$ eigenvalue $L / 2$. -/
lemma totalSpinZ_allUpKet (L : ℕ) :
    totalSpinZ L (allUpKet L) = ((L : ℂ) / 2) • allUpKet L := by
  rw [allUpKet_def, totalSpinZ_ket]
  have hd : downCount (fun _ : Fin L ↦ false) = 0 := by simp [downCount_def]
  rw [hd]; push_cast; simp

/-- The singlet-pair lowering operator $\frac{1}{\sqrt{2}}(S^-_\alpha - S^-_\beta)$ creating a
spin singlet across sites $\alpha$ and $\beta$ from the all-up state. -/
noncomputable def singletOp (α β : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (spinMinus α - spinMinus β)

/-- Definitional unfolding of `singletOp`. -/
lemma singletOp_def (α β : Fin L) :
    singletOp α β = ((Real.sqrt 2 : ℂ)⁻¹) • (spinMinus α - spinMinus β) := by rfl

/-- Coordinate action of `singletOp α β` on a state `ψ`. -/
lemma singletOp_apply (α β : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (singletOp α β ψ).ofLp x =
      (Real.sqrt 2 : ℂ)⁻¹ *
        ((if x α then ψ.ofLp (bitFlip α x) else 0) -
          (if x β then ψ.ofLp (bitFlip β x) else 0)) := by
  simp [singletOp_def]

/-- Swapping the two sites of `singletOp` negates the operator. -/
lemma singletOp_swap (α β : Fin L) : singletOp β α = -singletOp α β := by
  rw [singletOp_def, singletOp_def, ← smul_neg, neg_sub]

/-- Any two singlet-pair lowering operators commute pairwise. -/
lemma singletOp_comm (α β γ δ : Fin L) :
    singletOp α β ∘ₗ singletOp γ δ = singletOp γ δ ∘ₗ singletOp α β := by
  rw [singletOp_def, singletOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1; congr 1
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, spinMinus_comm α γ, spinMinus_comm α δ,
    spinMinus_comm β γ, spinMinus_comm β δ]
  abel

/-- Conjugating `singletOp α β` by a site permutation relabels its endpoints. -/
lemma permOp_comp_singletOp (σ : Equiv.Perm (Fin L)) (α β : Fin L) :
    permOp σ ∘ₗ singletOp α β = singletOp (σ α) (σ β) ∘ₗ permOp σ := by
  simp only [singletOp_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub,
    LinearMap.sub_comp, permOp_comp_spinMinus]

private lemma pairwise_commute_singletOp (s : Finset (Fin L)) (p : Fin L → Fin L) :
    (s : Set (Fin L)).Pairwise (Function.onFun Commute fun α ↦ singletOp α (p α)) :=
  fun α _ β _ _ ↦ singletOp_comm α (p α) β (p β)

/-- Commutative product of singlet-pair operators over a finite set `s` paired by `p`. -/
noncomputable def singletProdOp (s : Finset (Fin L)) (p : Fin L → Fin L) :
    Module.End ℂ (QubitSpace L) :=
  s.noncommProd (fun α ↦ singletOp α (p α)) (pairwise_commute_singletOp s p)

/-- The empty product of singlet-pair operators is the identity operator. -/
lemma singletProdOp_empty (p : Fin L → Fin L) :
    singletProdOp (∅ : Finset (Fin L)) p = LinearMap.id := by
  rw [singletProdOp, Finset.noncommProd_empty]; rfl

/-- Inserting a fresh site into `singletProdOp` prepends the corresponding `singletOp`. -/
lemma singletProdOp_insert {s : Finset (Fin L)} {a : Fin L} (ha : a ∉ s) (p : Fin L → Fin L) :
    singletProdOp (insert a s) p = singletOp a (p a) ∘ₗ singletProdOp s p := by
  classical
  rw [singletProdOp, Finset.noncommProd_insert_of_notMem s a _ _ ha]; rfl

end VacuumAndSinglet

/-! ### Hulthén bracket vectors and coordinate formula -/

section HulthenVectors

variable {L k : ℕ}

private lemma halfDiagram_involutive (D : TauCeti.HalfDiagram L k) :
    Function.Involutive D.val :=
  (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).1

private lemma halfDiagram_noncrossing (D : TauCeti.HalfDiagram L k) :
    D.val.IsNoncrossingMatching :=
  (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).2.1

private lemma halfDiagram_no_defect_under_arc (D : TauCeti.HalfDiagram L k) {a x : Fin L}
    (h1 : a < x) (h2 : x < D.val a) : D.val x ≠ x :=
  (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).2.2 h1 h2

/-- The set of left endpoints of arcs in a half-diagram $D$, i.e. sites $\alpha$ with
$\alpha < D(\alpha)$. -/
def leftEndpoints (D : TauCeti.HalfDiagram L k) : Finset (Fin L) :=
  Finset.univ.filter fun α ↦ α < D.val α

/-- Definitional unfolding of `leftEndpoints`. -/
lemma leftEndpoints_def (D : TauCeti.HalfDiagram L k) :
    leftEndpoints D = Finset.univ.filter fun α ↦ α < D.val α := by rfl

/-- Membership characterization for `leftEndpoints D`. -/
@[simp]
lemma mem_leftEndpoints (D : TauCeti.HalfDiagram L k) (α : Fin L) :
    α ∈ leftEndpoints D ↔ α < D.val α := by
  simp [leftEndpoints_def]

private lemma sum_univ_eq_leftEndpoints_add_defects (D : TauCeti.HalfDiagram L k) (f : Fin L → ℕ) :
    ∑ α : Fin L, f α =
      (∑ α ∈ leftEndpoints D, (f α + f (D.val α))) +
        ∑ α ∈ Finset.univ.filter (fun α : Fin L ↦ D.val α = α), f α := by
  let R : Finset (Fin L) := Finset.univ.filter fun α ↦ D.val α < α
  let F : Finset (Fin L) := Finset.univ.filter fun α ↦ D.val α = α
  have hinv := halfDiagram_involutive D
  have hdisjLR : Disjoint (leftEndpoints D) R := Finset.disjoint_left.mpr fun α h1 h2 ↦
    lt_asymm ((mem_leftEndpoints D α).mp h1) (Finset.mem_filter.mp h2).2
  have hdisjF : Disjoint (leftEndpoints D ∪ R) F := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    have hEq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | hR
    · exact lt_irrefl _ (hEq ▸ (mem_leftEndpoints D α).mp hL)
    · exact lt_irrefl _ (hEq ▸ (Finset.mem_filter.mp hR).2)
  have hunion : (leftEndpoints D ∪ R) ∪ F = Finset.univ := by
    ext α
    simp only [Finset.mem_union, mem_leftEndpoints, R, F, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy α (D.val α) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hRsum : ∑ β ∈ R, f β = ∑ α ∈ leftEndpoints D, f (D.val α) := by
    refine (Finset.sum_bij (fun α _ ↦ D.val α) ?_ (fun _ _ _ _ h ↦ D.val.injective h)
      ?_ fun _ _ ↦ rfl).symm
    · intro α hα; simpa [R, hinv α] using (mem_leftEndpoints D α).mp hα
    · intro β hβ
      exact ⟨D.val β, (mem_leftEndpoints D _).mpr (by simpa [hinv β] using
        (Finset.mem_filter.mp hβ).2), hinv β⟩
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisjF, Finset.sum_union hdisjLR, hRsum, ← Finset.sum_add_distrib]

/-- Partition identity $2\,|\mathrm{leftEndpoints}(D)| + k = L$ for a half-diagram on $L$ points
with $k$ defects. -/
lemma two_mul_card_leftEndpoints_add (D : TauCeti.HalfDiagram L k) :
    2 * (leftEndpoints D).card + k = L := by
  have h := sum_univ_eq_leftEndpoints_add_defects D (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    D.2.2] at h
  omega

/-- Number of arcs in a half-diagram on $L$ points with $k$ defects is $(L - k) / 2$. -/
lemma card_leftEndpoints (D : TauCeti.HalfDiagram L k) :
    (leftEndpoints D).card = (L - k) / 2 := by
  have h := two_mul_card_leftEndpoints_add D; omega

/-- The Hulthén bracket vector associated to a half-diagram `D : TauCeti.HalfDiagram L k`,
defined by applying the commuting product of singlet operators over all arcs of `D` to
`allUpKet L`. -/
noncomputable def hulthenHalfVec (D : TauCeti.HalfDiagram L k) : QubitSpace L :=
  singletProdOp (leftEndpoints D) D.val (allUpKet L)

/-- Definitional unfolding of `hulthenHalfVec` as a commuting operator product on `allUpKet L`. -/
lemma hulthenHalfVec_def (D : TauCeti.HalfDiagram L k) :
    hulthenHalfVec D = singletProdOp (leftEndpoints D) D.val (allUpKet L) := by rfl

/-- The singlet Hulthén bracket vector associated to a planar matching
`M : TauCeti.PlanarMatching L` (Section 2, lines 421–432). -/
noncomputable def hulthenSingletVec (M : TauCeti.PlanarMatching L) : QubitSpace L :=
  hulthenHalfVec ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M)

/-- Definitional unfolding of `hulthenSingletVec`. -/
lemma hulthenSingletVec_def (M : TauCeti.PlanarMatching L) :
    hulthenSingletVec M =
      hulthenHalfVec ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M) := by rfl

private lemma bitFlip_support_iff {s : Finset (Fin L)} {p : Fin L → Fin L} {a u v : Fin L}
    (ha : a ∉ s) (hpa_not_s : p a ∉ s) (ha_ne_p : ∀ α ∈ s, a ≠ p α)
    (hpa_ne_p : ∀ α ∈ s, p a ≠ p α) (huv : (u = a ∧ v = p a) ∨ (u = p a ∧ v = a))
    {x : Fin L → Bool} (hxu : x u = true) (hxv : x v = false) :
    ((∀ γ, γ ∉ s → (∀ α ∈ s, γ ≠ p α) → bitFlip u x γ = false) ∧
      ∀ α ∈ s, bitFlip u x α ≠ bitFlip u x (p α)) ↔
    ((∀ γ, γ ∉ insert a s → (∀ α ∈ insert a s, γ ≠ p α) → x γ = false) ∧
      ∀ α ∈ insert a s, x α ≠ x (p α)) := by
  have hu_ne_s : ∀ α ∈ s, α ≠ u := fun α hα h ↦ by
    rcases huv with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact ha (by rw [← hu, ← h]; exact hα)
    · exact hpa_not_s (by rw [← hu, ← h]; exact hα)
  have hu_ne_ps : ∀ α ∈ s, p α ≠ u := fun α hα h ↦ by
    rcases huv with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact ha_ne_p α hα (hu.symm.trans h.symm)
    · exact hpa_ne_p α hα (hu.symm.trans h.symm)
  have hxa_ne : x a ≠ x (p a) := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxu, hxv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun γ hγ1 hγ2 ↦ ?_, fun α hα ↦ ?_⟩
    · have hγu : γ ≠ u := by
        rcases huv with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact fun h ↦ hγ1 (by rw [h, hu]; exact Finset.mem_insert_self a s)
        · rw [hu]; exact hγ2 a (Finset.mem_insert_self a s)
      simpa [bitFlip_ne x hγu] using h1 γ (fun h ↦ hγ1 (Finset.mem_insert_of_mem h))
        fun α hα ↦ hγ2 α (Finset.mem_insert_of_mem hα)
    · rcases Finset.mem_insert.mp hα with rfl | hαs
      · exact hxa_ne
      · simpa [bitFlip_ne x (hu_ne_s α hαs), bitFlip_ne x (hu_ne_ps α hαs)] using h2 α hαs
  · rintro ⟨h1, h2⟩
    refine ⟨fun γ hγ1 hγ2 ↦ ?_, fun α hα ↦ ?_⟩
    · by_cases hγu : γ = u
      · subst hγu; simp [hxu]
      · rw [bitFlip_ne x hγu]
        by_cases hγv : γ = v
        · subst hγv; exact hxv
        · refine h1 γ (fun hm ↦ ?_) fun α hα ↦ ?_
          · rcases Finset.mem_insert.mp hm with rfl | hs
            · rcases huv with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact hγu hu.symm
              · exact hγv hv.symm
            · exact hγ1 hs
          · rcases Finset.mem_insert.mp hα with rfl | hs
            · rcases huv with ⟨_, hv⟩ | ⟨hu, _⟩
              · exact fun h ↦ hγv (h.trans hv.symm)
              · exact fun h ↦ hγu (h.trans hu.symm)
            · exact hγ2 α hs
    · rw [bitFlip_ne x (hu_ne_s α hα), bitFlip_ne x (hu_ne_ps α hα)]
      exact h2 α (Finset.mem_insert_of_mem hα)

private lemma singletProdOp_allUpKet_apply (s : Finset (Fin L)) (p : Fin L → Fin L)
    (hdisj : ∀ α ∈ s, p α ∉ s) (hinj : ∀ α ∈ s, ∀ β ∈ s, p α = p β → α = β)
    (x : Fin L → Bool) :
    (singletProdOp s p (allUpKet L)).ofLp x =
      if (∀ γ, γ ∉ s → (∀ α ∈ s, γ ≠ p α) → x γ = false) ∧ (∀ α ∈ s, x α ≠ x (p α)) then
        ((Real.sqrt 2 : ℂ)⁻¹) ^ s.card *
          (-1 : ℂ) ^ (s.filter fun α ↦ x (p α) = true).card
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [singletProdOp_empty, LinearMap.id_apply, allUpKet_apply]
    have hiff : (x = fun _ ↦ false) ↔ ∀ γ : Fin L, x γ = false :=
      ⟨fun h γ ↦ congrFun h γ, fun h ↦ funext h⟩
    simp [hiff]
  | insert a s ha ih =>
    have hdisj_s : ∀ α ∈ s, p α ∉ s := fun α hα hmem ↦
      hdisj α (Finset.mem_insert_of_mem hα) (Finset.mem_insert_of_mem hmem)
    have hinj_s : ∀ α ∈ s, ∀ β ∈ s, p α = p β → α = β := fun α hα β hβ ↦
      hinj α (Finset.mem_insert_of_mem hα) β (Finset.mem_insert_of_mem hβ)
    have hpa_not_mem : p a ∉ insert a s := hdisj a (Finset.mem_insert_self a s)
    have hpa_ne_a : p a ≠ a := fun h ↦ hpa_not_mem (by rw [h]; exact Finset.mem_insert_self a s)
    have hpa_not_s : p a ∉ s := fun h ↦ hpa_not_mem (Finset.mem_insert_of_mem h)
    have ha_ne_p : ∀ α ∈ s, a ≠ p α := fun α hα h ↦
      hdisj α (Finset.mem_insert_of_mem hα) (by rw [← h]; exact Finset.mem_insert_self a s)
    have hpa_ne_p : ∀ α ∈ s, p a ≠ p α := fun α hα h ↦
      ha ((hinj a (Finset.mem_insert_self a s) α (Finset.mem_insert_of_mem hα) h).symm ▸ hα)
    rw [singletProdOp_insert ha, LinearMap.comp_apply, singletOp_apply, ih hdisj_s hinj_s,
      ih hdisj_s hinj_s, Finset.card_insert_of_notMem ha]
    cases hxa : x a <;> cases hxpa : x (p a)
    · have hc : ¬ ((∀ γ, γ ∉ insert a s → (∀ α ∈ insert a s, γ ≠ p α) → x γ = false) ∧
          ∀ α ∈ insert a s, x α ≠ x (p α)) := fun ⟨_, h⟩ ↦
        h a (Finset.mem_insert_self a s) (by rw [hxa, hxpa])
      rw [ite_eq_right hc]; simp
    · have hiff := bitFlip_support_iff ha hpa_not_s ha_ne_p hpa_ne_p
        (Or.inr ⟨rfl, rfl⟩) hxpa hxa
      have hfilt : (s.filter fun α ↦ bitFlip (p a) x (p α) = true) =
          s.filter fun α ↦ x (p α) = true :=
        Finset.filter_congr fun α hα ↦ by rw [bitFlip_ne x (hpa_ne_p α hα).symm]
      have hfilt_ins : ((insert a s).filter fun α ↦ x (p α) = true) =
          insert a (s.filter fun α ↦ x (p α) = true) := by
        rw [Finset.filter_insert, ite_eq_left hxpa]
      have ha_nf : a ∉ s.filter fun α ↦ x (p α) = true := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [hiff, hfilt, hfilt_ins, Finset.card_insert_of_notMem ha_nf, Bool.false_eq_true,
        ↓reduceIte, zero_sub]
      split_ifs
      · simp only [pow_succ]; ring
      · simp
    · have hiff := bitFlip_support_iff ha hpa_not_s ha_ne_p hpa_ne_p
        (Or.inl ⟨rfl, rfl⟩) hxa hxpa
      have hfilt : (s.filter fun α ↦ bitFlip a x (p α) = true) =
          s.filter fun α ↦ x (p α) = true :=
        Finset.filter_congr fun α hα ↦ by rw [bitFlip_ne x (ha_ne_p α hα).symm]
      have hfilt_ins : ((insert a s).filter fun α ↦ x (p α) = true) =
          s.filter fun α ↦ x (p α) = true := by
        rw [Finset.filter_insert, ite_eq_right (by simp [hxpa])]
      simp only [hiff, hfilt, hfilt_ins, Bool.false_eq_true, ↓reduceIte, sub_zero]
      split_ifs
      · simp only [pow_succ]; ring
      · simp
    · have hc1 : ¬ ((∀ γ, γ ∉ s → (∀ α ∈ s, γ ≠ p α) → bitFlip a x γ = false) ∧
          ∀ α ∈ s, bitFlip a x α ≠ bitFlip a x (p α)) := fun ⟨h1, _⟩ ↦ by
        have h := h1 (p a) hpa_not_s hpa_ne_p
        rw [bitFlip_ne x hpa_ne_a, hxpa] at h; exact Bool.noConfusion h
      have hc2 : ¬ ((∀ γ, γ ∉ s → (∀ α ∈ s, γ ≠ p α) → bitFlip (p a) x γ = false) ∧
          ∀ α ∈ s, bitFlip (p a) x α ≠ bitFlip (p a) x (p α)) := fun ⟨h1, _⟩ ↦ by
        have h := h1 a ha ha_ne_p
        rw [bitFlip_ne x hpa_ne_a.symm, hxa] at h; exact Bool.noConfusion h
      have hc3 : ¬ ((∀ γ, γ ∉ insert a s → (∀ α ∈ insert a s, γ ≠ p α) → x γ = false) ∧
          ∀ α ∈ insert a s, x α ≠ x (p α)) := fun ⟨_, h⟩ ↦
        h a (Finset.mem_insert_self a s) (by rw [hxa, hxpa])
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]; simp

/-- Exact computational-basis coordinate formula for `hulthenHalfVec D`. -/
theorem hulthenHalfVec_apply (D : TauCeti.HalfDiagram L k) (x : Fin L → Bool) :
    (hulthenHalfVec D).ofLp x =
      if (∀ α, D.val α = α → x α = false) ∧ (∀ α, α < D.val α → x α ≠ x (D.val α)) then
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (leftEndpoints D).card *
          (-1 : ℂ) ^ ((leftEndpoints D).filter fun α ↦ x (D.val α) = true).card
      else 0 := by
  have hinv := halfDiagram_involutive D
  have hdisj : ∀ α ∈ leftEndpoints D, D.val α ∉ leftEndpoints D := fun α hα hmem ↦
    lt_asymm ((mem_leftEndpoints D α).mp hα)
      (by simpa [hinv α] using (mem_leftEndpoints D _).mp hmem)
  rw [hulthenHalfVec, singletProdOp_allUpKet_apply _ _ hdisj (fun _ _ _ _ h ↦ D.val.injective h) x]
  have hcond :
      ((∀ γ, γ ∉ leftEndpoints D → (∀ α ∈ leftEndpoints D, γ ≠ D.val α) → x γ = false) ∧
        ∀ α ∈ leftEndpoints D, x α ≠ x (D.val α)) ↔
      ((∀ α, D.val α = α → x α = false) ∧ ∀ α, α < D.val α → x α ≠ x (D.val α)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun γ hγ ↦ h1 γ (by simp [hγ]) fun α hα heq ↦ ?_, fun α hα ↦ h2 α (by simpa)⟩
      have : α = γ := by rw [← hinv α, ← heq, hγ]
      subst this; exact lt_irrefl _ (hγ ▸ (mem_leftEndpoints D _).mp hα)
    · rintro ⟨h1, h2⟩
      refine ⟨fun γ hγ1 hγ2 ↦ h1 γ ?_, fun α hα ↦ h2 α ((mem_leftEndpoints D α).mp hα)⟩
      rcases lt_or_eq_of_le (not_lt.mp (mt (mem_leftEndpoints D γ).mpr hγ1)) with hlt | heq
      · exact absurd (hinv γ).symm (hγ2 (D.val γ) (by simpa [hinv γ] using hlt))
      · exact heq
  simp only [hcond]

/-- Coordinate formula for a singlet Hulthén bracket vector `hulthenSingletVec M`. -/
lemma hulthenSingletVec_apply (M : TauCeti.PlanarMatching L) (x : Fin L → Bool) :
    (hulthenSingletVec M).ofLp x =
      if ∀ α, α < M.1.val α → x α ≠ x (M.1.val α) then
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (leftEndpoints
          ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M)).card *
          (-1 : ℂ) ^ (((leftEndpoints
            ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M)).filter
            fun α ↦ x (M.1.val α) = true).card)
      else 0 := by
  rw [hulthenSingletVec_def, hulthenHalfVec_apply,
    TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val]
  have hiff : ((∀ α, M.1.val α = α → x α = false) ∧ ∀ α, α < M.1.val α → x α ≠ x (M.1.val α)) ↔
      ∀ α, α < M.1.val α → x α ≠ x (M.1.val α) :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun α hα ↦ absurd hα (M.1.apply_ne α), h⟩⟩
  simp only [hiff]

end HulthenVectors

/-! ### $\mathfrak{su}(2)$ highest-weight and Casimir eigenvector properties -/

section HighestWeight

variable {L k : ℕ}

/-- Coordinate formula for $S^{(3)}_{\mathrm{tot}}$ in the computational basis. -/
lemma totalSpinZ_apply (L : ℕ) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (totalSpinZ L ψ).ofLp x = ((L : ℂ) / 2 - (downCount x : ℂ)) * ψ.ofLp x := by
  rw [totalSpinZ_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ α : Fin L, (spinZ α ψ).ofLp x =
      ((1 / 2 : ℂ) - if x α = true then 1 else 0) * ψ.ofLp x := fun α ↦ by
    rw [spinZ_apply]
    cases x α
    · simp
    · simp; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount_def]
  congr 1; ring

/-- Every Hulthén bracket vector `hulthenHalfVec D` is an $S^{(3)}_{\mathrm{tot}}$-eigenvector
with eigenvalue $k / 2$. -/
theorem totalSpinZ_hulthenHalfVec (D : TauCeti.HalfDiagram L k) :
    totalSpinZ L (hulthenHalfVec D) = ((k : ℂ) / 2) • hulthenHalfVec D := by
  ext x
  rw [totalSpinZ_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h0 : (hulthenHalfVec D).ofLp x = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [hulthenHalfVec_apply] at h0
    have hcond : (∀ α, D.val α = α → x α = false) ∧ (∀ α, α < D.val α → x α ≠ x (D.val α)) := by
      by_contra hc; exact h0 (ite_eq_right hc)
    have hdown : downCount x = (leftEndpoints D).card := by
      rw [downCount_def, Finset.card_filter, sum_univ_eq_leftEndpoints_add_defects D]
      have hF : ∑ α ∈ Finset.univ.filter (fun α : Fin L ↦ D.val α = α),
          (if x α = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by simp [hcond.1 α (Finset.mem_filter.mp hα).2]
      have hA : ∑ α ∈ leftEndpoints D,
          ((if x α = true then 1 else 0) + (if x (D.val α) = true then 1 else 0)) =
          (leftEndpoints D).card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hne := hcond.2 α ((mem_leftEndpoints D α).mp hα)
        cases h1 : x α <;> cases h2 : x (D.val α)
        · exact absurd (h1.trans h2.symm) hne
        · rfl
        · rfl
        · exact absurd (h1.trans h2.symm) hne
      rw [hF, add_zero, hA]
    have hL : (2 : ℂ) * ((leftEndpoints D).card : ℂ) + (k : ℂ) = (L : ℂ) := by
      exact_mod_cast two_mul_card_leftEndpoints_add D
    rw [hdown]; congr 1; linear_combination -hL / 2

private lemma commutatorOp_totalSpinPlus_spinMinus (α : Fin L) :
    commutatorOp (totalSpinPlus L) (spinMinus α) = (2 : ℂ) • spinZ α := by
  rw [totalSpinPlus_def, commutatorOp_def, linearMap_sum_comp, linearMap_comp_sum,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single α]
  · exact commutatorOp_spinPlus_spinMinus_same α
  · intro β _ hβα; rw [spinPlus_spinMinus_comm hβα, sub_self]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma totalSpinPlus_comp_singletOp (α β : Fin L) :
    totalSpinPlus L ∘ₗ singletOp α β =
      singletOp α β ∘ₗ totalSpinPlus L +
        ((Real.sqrt 2 : ℂ)⁻¹ * 2) • (spinZ α - spinZ β) := by
  have hα : totalSpinPlus L ∘ₗ spinMinus α =
      spinMinus α ∘ₗ totalSpinPlus L + (2 : ℂ) • spinZ α :=
    eq_add_of_sub_eq' (by simpa [commutatorOp_def] using commutatorOp_totalSpinPlus_spinMinus α)
  have hβ : totalSpinPlus L ∘ₗ spinMinus β =
      spinMinus β ∘ₗ totalSpinPlus L + (2 : ℂ) • spinZ β :=
    eq_add_of_sub_eq' (by simpa [commutatorOp_def] using commutatorOp_totalSpinPlus_spinMinus β)
  rw [singletOp_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub,
    LinearMap.sub_comp, hα, hβ, mul_smul]
  simp only [smul_sub, smul_add]; abel

private lemma spinZ_comp_singletProdOp_of_disjoint (s : Finset (Fin L)) (p : Fin L → Fin L)
    {γ : Fin L} (hγ1 : γ ∉ s) (hγ2 : ∀ α ∈ s, γ ≠ p α) :
    spinZ γ ∘ₗ singletProdOp s p = singletProdOp s p ∘ₗ spinZ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [singletProdOp_empty]
  | insert a s ha ih =>
    have hγa : γ ≠ a := fun h ↦ hγ1 (by rw [h]; exact Finset.mem_insert_self a s)
    have hγpa : γ ≠ p a := hγ2 a (Finset.mem_insert_self a s)
    have hcomm : spinZ γ ∘ₗ singletOp a (p a) = singletOp a (p a) ∘ₗ spinZ γ := by
      simp only [singletOp_def, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub,
        LinearMap.sub_comp, spinZ_spinMinus_comm hγa, spinZ_spinMinus_comm hγpa]
    rw [singletProdOp_insert ha, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc,
      ih (fun h ↦ hγ1 (Finset.mem_insert_of_mem h))
        fun α hα ↦ hγ2 α (Finset.mem_insert_of_mem hα),
      ← LinearMap.comp_assoc]

private lemma totalSpinPlus_singletProdOp_allUpKet (s : Finset (Fin L)) (p : Fin L → Fin L)
    (hdisj : ∀ α ∈ s, p α ∉ s) (hinj : ∀ α ∈ s, ∀ β ∈ s, p α = p β → α = β) :
    totalSpinPlus L (singletProdOp s p (allUpKet L)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [singletProdOp_empty, LinearMap.id_apply, totalSpinPlus_allUpKet]
  | insert a s ha ih =>
    have hdisj_s : ∀ α ∈ s, p α ∉ s := fun α hα hmem ↦
      hdisj α (Finset.mem_insert_of_mem hα) (Finset.mem_insert_of_mem hmem)
    have hinj_s : ∀ α ∈ s, ∀ β ∈ s, p α = p β → α = β := fun α hα β hβ ↦
      hinj α (Finset.mem_insert_of_mem hα) β (Finset.mem_insert_of_mem hβ)
    have hpa_not_s : p a ∉ s := fun h ↦
      hdisj a (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem h)
    have ha_ne_p : ∀ α ∈ s, a ≠ p α := fun α hα h ↦
      hdisj α (Finset.mem_insert_of_mem hα) (by rw [← h]; exact Finset.mem_insert_self a s)
    have hpa_ne_p : ∀ α ∈ s, p a ≠ p α := fun α hα h ↦
      ha ((hinj a (Finset.mem_insert_self a s) α (Finset.mem_insert_of_mem hα) h).symm ▸ hα)
    have hz_diff : (spinZ a - spinZ (p a)) (allUpKet L) = 0 := by
      simp [allUpKet_def, spinZ_ket]
    have hz_comm : (spinZ a - spinZ (p a)) ∘ₗ singletProdOp s p =
        singletProdOp s p ∘ₗ (spinZ a - spinZ (p a)) := by
      rw [LinearMap.sub_comp, LinearMap.comp_sub,
        spinZ_comp_singletProdOp_of_disjoint s p ha ha_ne_p,
        spinZ_comp_singletProdOp_of_disjoint s p hpa_not_s hpa_ne_p]
    rw [singletProdOp_insert ha, LinearMap.comp_apply, ← LinearMap.comp_apply,
      totalSpinPlus_comp_singletOp, LinearMap.add_apply, LinearMap.comp_apply,
      ih hdisj_s hinj_s, map_zero, zero_add, LinearMap.smul_apply, ← LinearMap.comp_apply,
      hz_comm, LinearMap.comp_apply, hz_diff, map_zero, smul_zero]

/-- Every Hulthén bracket vector `hulthenHalfVec D` is a highest-weight vector:
$S^+_{\mathrm{tot}} \Phi_D = 0$. -/
theorem totalSpinPlus_hulthenHalfVec (D : TauCeti.HalfDiagram L k) :
    totalSpinPlus L (hulthenHalfVec D) = 0 := by
  have hinv := halfDiagram_involutive D
  refine totalSpinPlus_singletProdOp_allUpKet (leftEndpoints D) D.val ?_ fun _ _ _ _ h ↦
    D.val.injective h
  intro α hα hmem
  exact lt_asymm ((mem_leftEndpoints D α).mp hα)
    (by simpa [hinv α] using (mem_leftEndpoints D _).mp hmem)

/-- Every Hulthén bracket vector `hulthenHalfVec D` is a Casimir eigenvector with eigenvalue
$(k / 2)(k / 2 + 1)$. -/
theorem casimirOp_hulthenHalfVec (D : TauCeti.HalfDiagram L k) :
    casimirOp L (hulthenHalfVec D) =
      (((k : ℂ) / 2) * ((k : ℂ) / 2 + 1)) • hulthenHalfVec D := by
  rw [casimirOp_eq_z_sq_add_z_add_minus_plus, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, totalSpinPlus_hulthenHalfVec, map_zero, add_zero,
    totalSpinZ_hulthenHalfVec, map_smul, totalSpinZ_hulthenHalfVec, smul_smul, ← add_smul]
  congr 1; ring

/-- Every singlet Hulthén bracket vector `hulthenSingletVec M` lies in the spin-singlet subspace
$\ker(\mathcal{C}_{\mathrm{tot}})$. -/
theorem casimirOp_hulthenSingletVec (M : TauCeti.PlanarMatching L) :
    casimirOp L (hulthenSingletVec M) = 0 := by
  rw [hulthenSingletVec_def, casimirOp_hulthenHalfVec]; simp

/-- Membership of `hulthenHalfVec D` in the highest-weight subspace for $k$ defects. -/
lemma hulthenHalfVec_mem_highestWeight (D : TauCeti.HalfDiagram L k) :
    hulthenHalfVec D ∈
      LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id) :=
  ⟨LinearMap.mem_ker.mpr (totalSpinPlus_hulthenHalfVec D),
    LinearMap.mem_ker.mpr (by simp [totalSpinZ_hulthenHalfVec D])⟩

/-- Membership of `hulthenSingletVec M` in $\ker(\mathcal{C}_{\mathrm{tot}})$. -/
lemma hulthenSingletVec_mem_ker_casimirOp (M : TauCeti.PlanarMatching L) :
    hulthenSingletVec M ∈ LinearMap.ker (casimirOp L) :=
  LinearMap.mem_ker.mpr (casimirOp_hulthenSingletVec M)

end HighestWeight

/-! ### Linear independence, dimension count, and Hulthén bracket basis theorem -/

section LinearIndependenceAndBasis

variable {L k : ℕ}

/-- Leading computational-basis bitstring of a half-diagram $D$: `true` ($\downarrow$) on right
endpoints ($D(\alpha) < \alpha$) and `false` ($\uparrow$) on left endpoints and defects. -/
def leadingBit (D : TauCeti.HalfDiagram L k) : Fin L → Bool :=
  fun α ↦ decide (D.val α < α)

/-- Definitional unfolding of `leadingBit`. -/
lemma leadingBit_def (D : TauCeti.HalfDiagram L k) :
    leadingBit D = fun α ↦ decide (D.val α < α) := by rfl

private lemma leadingBit_eq_of_minimal_right {D₁ D₂ : TauCeti.HalfDiagram L k}
    (hlead : ∀ α, D₁.val α < α ↔ D₂.val α < α)
    {b : Fin L} (hb1 : D₁.val b < b) (hmin : ∀ c < b, D₁.val c < c → D₁.val c = D₂.val c)
    (hlt : D₁.val b < D₂.val b) : False := by
  have hinv1 := halfDiagram_involutive D₁
  have hinv2 := halfDiagram_involutive D₂
  set a₁ := D₁.val b
  set a₂ := D₂.val b
  have hb2 : a₂ < b := (hlead b).mp hb1
  have ha1_partner : D₁.val a₁ = b := hinv1 b
  have ha2_partner : D₂.val a₂ = b := hinv2 b
  have ha2_mem : D₁.val a₂ ∈ Set.Ioo a₁ b := by
    simpa [ha1_partner] using (halfDiagram_noncrossing D₁).apply_mem_Ioo hinv1 hlt
      (ha1_partner.symm ▸ hb2)
  have ha2_ne : D₁.val a₂ ≠ a₂ := halfDiagram_no_defect_under_arc D₁ hlt (ha1_partner.symm ▸ hb2)
  have ha2_not_right : ¬ D₁.val a₂ < a₂ := fun h ↦ by
    have h2 : D₂.val a₂ < a₂ := (hlead a₂).mp h
    rw [ha2_partner] at h2; exact lt_asymm hb2 h2
  have ha2_left : a₂ < D₁.val a₂ := lt_of_le_of_ne (not_lt.mp ha2_not_right) ha2_ne.symm
  set c := D₁.val a₂
  have hc_right : D₁.val c < c := by simpa [c, hinv1 a₂] using ha2_left
  have hc_partner : D₂.val c = a₂ := by rw [← hmin c ha2_mem.2 hc_right]; exact hinv1 a₂
  have hcb : c = b := by rw [← hinv2 c, hc_partner, ha2_partner]
  exact ha2_mem.2.ne hcb

/-- A half-diagram is uniquely determined by its set of right endpoints (`leadingBit`). -/
theorem leadingBit_injective : Function.Injective (leadingBit (L := L) (k := k)) := by
  intro D₁ D₂ h
  have hinv1 := halfDiagram_involutive D₁
  have hinv2 := halfDiagram_involutive D₂
  have hlead : ∀ α, D₁.val α < α ↔ D₂.val α < α := fun α ↦ by
    simpa [leadingBit_def] using congrFun h α
  have hright : ∀ b, D₁.val b < b → D₁.val b = D₂.val b := by
    by_contra hne
    push Not at hne
    let S : Finset (Fin L) := Finset.univ.filter fun β ↦ D₁.val β < β ∧ D₁.val β ≠ D₂.val β
    have hS : S.Nonempty := by
      obtain ⟨b, hb1, hbne⟩ := hne
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1, hbne⟩⟩
    let b := S.min' hS
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hmin : ∀ c < b, D₁.val c < c → D₁.val c = D₂.val c := fun c hcb hc1 ↦ by
      by_contra hcne
      exact lt_irrefl b (lt_of_le_of_lt
        (Finset.min'_le S c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1, hcne⟩)) hcb)
    rcases lt_or_gt_of_ne hb_mem.2.2 with hlt | hgt
    · exact leadingBit_eq_of_minimal_right hlead hb_mem.2.1 hmin hlt
    · exact leadingBit_eq_of_minimal_right (fun α ↦ (hlead α).symm) ((hlead b).mp hb_mem.2.1)
        (fun c hcb hc2 ↦ (hmin c hcb ((hlead c).mpr hc2)).symm) hgt
  refine Subtype.ext (Equiv.ext fun α ↦ ?_)
  rcases lt_trichotomy (D₁.val α) α with hlt | heq | hgt
  · exact hright α hlt
  · rcases lt_trichotomy (D₂.val α) α with h2 | h2 | h2
    · exact absurd ((hlead α).mpr h2) (by rw [heq]; exact lt_irrefl _)
    · rw [heq, h2]
    · have hb1 : D₁.val (D₂.val α) < D₂.val α :=
        (hlead (D₂.val α)).mpr (by simpa [hinv2 α] using h2)
      have hEq := hright (D₂.val α) hb1
      rw [hinv2 α] at hEq
      have hα : D₁.val α = D₂.val α :=
        calc D₁.val α = D₁.val (D₁.val (D₂.val α)) := by rw [hEq]
          _ = D₂.val α := hinv1 _
      exact absurd (hα ▸ h2) (by rw [heq]; exact lt_irrefl _)
  · have hEq := hright (D₁.val α) (by simpa [hinv1 α] using hgt)
    rw [hinv1 α] at hEq
    rw [← hinv2 (D₁.val α), ← hEq]

/-- The leading-bitstring coordinate of `hulthenHalfVec D` is nonzero. -/
theorem hulthenHalfVec_leadingBit_ne_zero (D : TauCeti.HalfDiagram L k) :
    (hulthenHalfVec D).ofLp (leadingBit D) ≠ 0 := by
  have hinv := halfDiagram_involutive D
  rw [hulthenHalfVec_apply]
  have h1 : ∀ α, D.val α = α → leadingBit D α = false := fun α hα ↦ by
    simp [leadingBit_def, hα]
  have h2 : ∀ α, α < D.val α → leadingBit D α ≠ leadingBit D (D.val α) := fun α hα ↦ by
    simp [leadingBit_def, hinv α, hα, not_lt.mpr hα.le]
  rw [ite_eq_left ⟨h1, h2⟩]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hsqrt)) (pow_ne_zero _ (by norm_num))

/-- Sum of $0$-indexed positions of spin-down (`true`) sites in a bitstring `x`. -/
def posSum (x : Fin L → Bool) : ℕ :=
  ∑ α : Fin L, if x α = true then (α : ℕ) else 0

/-- Definitional unfolding of `posSum`. -/
lemma posSum_def (x : Fin L → Bool) :
    posSum x = ∑ α : Fin L, if x α = true then (α : ℕ) else 0 := by rfl

private lemma posSum_eq_sum_leftEndpoints (D : TauCeti.HalfDiagram L k) {x : Fin L → Bool}
    (hdef : ∀ α, D.val α = α → x α = false) :
    posSum x =
      ∑ α ∈ leftEndpoints D,
        ((if x α = true then (α : ℕ) else 0) +
          (if x (D.val α) = true then (D.val α : ℕ) else 0)) := by
  rw [posSum_def, sum_univ_eq_leftEndpoints_add_defects D]
  have hF : ∑ α ∈ Finset.univ.filter (fun α : Fin L ↦ D.val α = α),
      (if x α = true then (α : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by simp [hdef α (Finset.mem_filter.mp hα).2]
  rw [hF, add_zero]

/-- Triangular maximality of `leadingBit D` under `posSum`: every computational basis bitstring in
the support of `hulthenHalfVec D` has `posSum x ≤ posSum (leadingBit D)`, with equality iff
`x = leadingBit D`. -/
theorem posSum_le_of_hulthenHalfVec_ne_zero (D : TauCeti.HalfDiagram L k) {x : Fin L → Bool}
    (hx : (hulthenHalfVec D).ofLp x ≠ 0) :
    posSum x ≤ posSum (leadingBit D) ∧ (posSum x = posSum (leadingBit D) ↔ x = leadingBit D) := by
  have hinv := halfDiagram_involutive D
  rw [hulthenHalfVec_apply] at hx
  have hcond : (∀ α, D.val α = α → x α = false) ∧ (∀ α, α < D.val α → x α ≠ x (D.val α)) := by
    by_contra hc; exact hx (ite_eq_right hc)
  have hdef_lead : ∀ α, D.val α = α → leadingBit D α = false := fun α hα ↦ by
    simp [leadingBit_def, hα]
  have hsum_x := posSum_eq_sum_leftEndpoints D hcond.1
  have hsum_lead : posSum (leadingBit D) = ∑ α ∈ leftEndpoints D, (D.val α : ℕ) := by
    rw [posSum_eq_sum_leftEndpoints D hdef_lead]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hlt := (mem_leftEndpoints D α).mp hα
    simp [leadingBit_def, hinv α, hlt, not_lt.mpr hlt.le]
  have hterm : ∀ α ∈ leftEndpoints D,
      (if x α = true then (α : ℕ) else 0) +
        (if x (D.val α) = true then (D.val α : ℕ) else 0) ≤ (D.val α : ℕ) := by
    intro α hα
    have hlt := (mem_leftEndpoints D α).mp hα
    have hne := hcond.2 α hlt
    cases hxa : x α <;> cases hxd : x (D.val α)
    · exact absurd (hxa.trans hxd.symm) hne
    · simp
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero]; exact le_of_lt hlt
    · exact absurd (hxa.trans hxd.symm) hne
  refine ⟨by rw [hsum_x, hsum_lead]; exact Finset.sum_le_sum hterm,
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [hsum_x, hsum_lead, Finset.sum_eq_sum_iff_of_le hterm] at heq
  have harc : ∀ α, α < D.val α → x α = false ∧ x (D.val α) = true := fun α hlt ↦ by
    have hEq := heq α ((mem_leftEndpoints D α).mpr hlt)
    have hne := hcond.2 α hlt
    cases hxa : x α <;> cases hxd : x (D.val α)
    · exact absurd (hxa.trans hxd.symm) hne
    · exact ⟨rfl, rfl⟩
    · simp only [hxa, hxd, ↓reduceIte, Bool.false_eq_true, add_zero] at hEq
      exact absurd hEq (ne_of_lt hlt)
    · exact absurd (hxa.trans hxd.symm) hne
  funext γ
  rcases lt_trichotomy γ (D.val γ) with hlt | hdef | hgt
  · rw [(harc γ hlt).1]; simp [leadingBit_def, not_lt.mpr hlt.le]
  · rw [hcond.1 γ hdef.symm, hdef_lead γ hdef.symm]
  · have hEq := (harc (D.val γ) (by simpa [hinv γ] using hgt)).2
    rw [hinv γ] at hEq
    rw [hEq]; simp [leadingBit_def, hgt]

/-- The Hulthén bracket vectors `hulthenHalfVec` are linearly independent over `ℂ`. -/
theorem linearIndependent_hulthenHalfVec (L k : ℕ) :
    LinearIndependent ℂ (hulthenHalfVec (L := L) (k := k)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (TauCeti.HalfDiagram L k) := Finset.univ.filter fun D ↦ c D ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨D, hD⟩ := hne
    exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD⟩⟩
  obtain ⟨D₀, hD₀S, hmax⟩ := Finset.exists_max_image S (fun D ↦ posSum (leadingBit D)) hS
  have heval :
      (∑ D : TauCeti.HalfDiagram L k, c D • hulthenHalfVec D).ofLp (leadingBit D₀) = 0 := by
    rw [hc]; simp
  have hsum_ofLp :
      (∑ D : TauCeti.HalfDiagram L k, c D • hulthenHalfVec D).ofLp (leadingBit D₀) =
        ∑ D : TauCeti.HalfDiagram L k, c D * (hulthenHalfVec D).ofLp (leadingBit D₀) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun D _ ↦ by simp [PiLp.smul_apply]
  rw [hsum_ofLp, Finset.sum_eq_single D₀] at heval
  · exact mul_ne_zero (Finset.mem_filter.mp hD₀S).2 (hulthenHalfVec_leadingBit_ne_zero D₀) heval
  · intro D _ hDD₀
    by_cases hcD : c D = 0
    · simp [hcD]
    · by_contra hterm
      have hnz : (hulthenHalfVec D).ofLp (leadingBit D₀) ≠ 0 := fun h ↦ hterm (by simp [h])
      have hpos := posSum_le_of_hulthenHalfVec_ne_zero D hnz
      have hDS : D ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ D, hcD⟩
      exact hDD₀ (leadingBit_injective (hpos.2.mp (le_antisymm hpos.1 (hmax D hDS)))).symm
  · intro h; exact absurd (Finset.mem_univ D₀) h

/-- The singlet Hulthén bracket vectors `hulthenSingletVec` are linearly independent over `ℂ`. -/
theorem linearIndependent_hulthenSingletVec (L : ℕ) :
    LinearIndependent ℂ (hulthenSingletVec (L := L)) :=
  (linearIndependent_hulthenHalfVec L 0).comp
    (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm
    (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm.injective

/-- The $S^{(3)}_{\mathrm{tot}}$ weight subspace of `QubitSpace L` with eigenvalue $L/2 - d$,
consisting of vectors supported on computational basis kets with $d$ spin-down sites. -/
noncomputable def weightSubspace (L d : ℕ) : Submodule ℂ (QubitSpace L) :=
  LinearMap.ker (totalSpinZ L - ((L : ℂ) / 2 - (d : ℂ)) • LinearMap.id)

/-- Membership in `weightSubspace L d` is equivalent to vanishing outside bitstrings of
`downCount = d`. -/
lemma mem_weightSubspace_iff {L d : ℕ} {ψ : QubitSpace L} :
    ψ ∈ weightSubspace L d ↔ ∀ x : Fin L → Bool, downCount x ≠ d → ψ.ofLp x = 0 := by
  rw [weightSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, WithLp.ext_iff, funext_iff]
  constructor
  · intro h x hx
    have h' := h x
    rw [totalSpinZ_apply, PiLp.smul_apply, smul_eq_mul] at h'
    have hmul : ((d : ℂ) - (downCount x : ℂ)) * ψ.ofLp x = 0 := by linear_combination h'
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd (Nat.cast_injective (sub_eq_zero.mp h0).symm) hx
    · exact h0
  · intro h x
    rw [totalSpinZ_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : downCount x = d
    · rw [hx]
    · rw [h x hx, mul_zero, mul_zero]

/-- Exact dimension of `weightSubspace L d` is $\binom{L}{d}$. -/
theorem finrank_weightSubspace (L d : ℕ) :
    Module.finrank ℂ (weightSubspace L d) = L.choose d := by
  classical
  let eLin : weightSubspace L d ≃ₗ[ℂ] ({x : Fin L → Bool // downCount x = d} → ℂ) :=
    { toFun := fun ψ x ↦ ψ.1.ofLp x.1
      invFun := fun c ↦ ⟨WithLp.toLp 2 fun x ↦ if h : downCount x = d then c ⟨x, h⟩ else 0,
        mem_weightSubspace_iff.mpr fun x hx ↦ dite_eq_right hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ Subtype.ext <| by
        ext x
        dsimp only
        by_cases hx : downCount x = d
        · exact dite_eq_left hx
        · rw [dite_eq_right hx, (mem_weightSubspace_iff.mp ψ.2 x hx).symm]
      right_inv := fun c ↦ funext fun x ↦ dite_eq_left x.2 }
  rw [eLin.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  let eSet : {x : Fin L → Bool // downCount x = d} ≃
      {s : Finset (Fin L) // s ∈ Finset.powersetCard d (Finset.univ : Finset (Fin L))} :=
    { toFun := fun x ↦ ⟨Finset.univ.filter fun α ↦ x.1 α = true,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, downCount_def x.1 ▸ x.2⟩⟩
      invFun := fun s ↦ ⟨fun α ↦ decide (α ∈ s.1), by
        have hs : s.1.card = d := (Finset.mem_powersetCard.mp s.2).2
        simp [downCount_def, hs]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun α ↦ by simp
      right_inv := fun s ↦ Subtype.ext <| Finset.ext fun α ↦ by simp }
  rw [Fintype.card_congr eSet, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma totalSpinPlus_mem_weightSubspace {L d : ℕ} {ψ : QubitSpace L}
    (hψ : ψ ∈ weightSubspace L (d + 1)) :
    totalSpinPlus L ψ ∈ weightSubspace L d := by
  have hz : totalSpinZ L ψ = ((L : ℂ) / 2 - ((d + 1 : ℕ) : ℂ)) • ψ :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hψ)
  have hcomm := LinearMap.congr_fun (commutatorOp_totalSpinZ_totalSpinPlus L) ψ
  rw [commutatorOp_apply] at hcomm
  have h1 : totalSpinZ L (totalSpinPlus L ψ) =
      totalSpinPlus L (totalSpinZ L ψ) + totalSpinPlus L ψ :=
    eq_add_of_sub_eq' hcomm
  rw [weightSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, h1, hz, map_smul, Nat.cast_add, Nat.cast_one]
  conv_lhs => arg 2; rw [← one_smul ℂ (totalSpinPlus L ψ)]
  rw [← add_smul]
  congr 1; ring

private lemma totalSpinMinus_mem_weightSubspace {L d : ℕ} {ψ : QubitSpace L}
    (hψ : ψ ∈ weightSubspace L d) :
    totalSpinMinus L ψ ∈ weightSubspace L (d + 1) := by
  have hz : totalSpinZ L ψ = ((L : ℂ) / 2 - (d : ℂ)) • ψ :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hψ)
  have hcomm := LinearMap.congr_fun (commutatorOp_totalSpinZ_totalSpinMinus L) ψ
  rw [commutatorOp_apply, LinearMap.neg_apply] at hcomm
  have h1 : totalSpinZ L (totalSpinMinus L ψ) =
      totalSpinMinus L (totalSpinZ L ψ) - totalSpinMinus L ψ := by
    rw [sub_eq_add_neg, ← hcomm]; abel
  rw [weightSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, h1, hz, map_smul, Nat.cast_add, Nat.cast_one]
  conv_lhs => arg 2; rw [← one_smul ℂ (totalSpinMinus L ψ)]
  rw [← sub_smul]
  congr 1; ring

private lemma totalSpinMinus_eq_zero_imp_zero {L d : ℕ} (hd : 2 * d < L) {φ : QubitSpace L}
    (hφ : φ ∈ weightSubspace L d) (hm : totalSpinMinus L φ = 0) : φ = 0 := by
  have hz : totalSpinZ L φ = ((L : ℂ) / 2 - (d : ℂ)) • φ :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hφ)
  have hnorm := norm_sq_totalSpinMinus_sub_totalSpinPlus L φ
  have hinner : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hm, norm_zero, sq, mul_zero, zero_sub, hz, inner_smul_right, hinner] at hnorm
  have hre : (((L : ℂ) / 2 - (d : ℂ)) * ((‖φ‖ ^ 2 : ℝ) : ℂ)).re =
      ((L : ℝ) / 2 - (d : ℝ)) * ‖φ‖ ^ 2 := by
    have hcast : ((L : ℂ) / 2 - (d : ℂ)) = (((L : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hnorm
  have hpos : (0 : ℝ) < (L : ℝ) / 2 - (d : ℝ) := by
    have : (2 * d : ℝ) < (L : ℝ) := by exact_mod_cast hd
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ‖totalSpinPlus L φ‖, sq_nonneg ‖φ‖]))

private noncomputable def totalSpinPlusRestrict (L d : ℕ) :
    weightSubspace L (d + 1) →ₗ[ℂ] weightSubspace L d where
  toFun ψ := ⟨totalSpinPlus L ψ.1, totalSpinPlus_mem_weightSubspace ψ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private noncomputable def kerTotalSpinPlusRestrictEquiv (L d : ℕ) :
    LinearMap.ker (totalSpinPlusRestrict L d) ≃ₗ[ℂ]
      ↥(LinearMap.ker (totalSpinPlus L) ⊓ weightSubspace L (d + 1)) where
  toFun x := ⟨x.1.1, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.2)), x.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp y.2.1))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact dimension of the highest-weight subspace $\ker(S^+_{\mathrm{tot}}) \cap
\ker(S^{(3)}_{\mathrm{tot}} - \frac{k}{2}\mathbbm{1})$ is `TauCeti.halfCount L k` whenever
$k \le L$ and $L + k$ is even. -/
theorem finrank_highestWeightSubspace {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) :
    Module.finrank ℂ
      ↥(LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id)) =
      TauCeti.halfCount L k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [TauCeti.halfCount_self]
    have hW : LinearMap.ker (totalSpinZ k - ((k : ℂ) / 2) • LinearMap.id) = weightSubspace k 0 := by
      simp [weightSubspace]
    rw [hW]
    have hle : Module.finrank ℂ ↥(LinearMap.ker (totalSpinPlus k) ⊓ weightSubspace k 0) ≤ 1 := by
      calc Module.finrank ℂ ↥(LinearMap.ker (totalSpinPlus k) ⊓ weightSubspace k 0)
          ≤ Module.finrank ℂ (weightSubspace k 0) := Submodule.finrank_mono inf_le_right
        _ = k.choose 0 := finrank_weightSubspace k 0
        _ = 1 := Nat.choose_zero_right k
    have hne : allUpKet k ∈ LinearMap.ker (totalSpinPlus k) ⊓ weightSubspace k 0 :=
      ⟨LinearMap.mem_ker.mpr (totalSpinPlus_allUpKet k),
        LinearMap.mem_ker.mpr (by simp [totalSpinZ_allUpKet])⟩
    have hpos : 0 < Module.finrank ℂ ↥(LinearMap.ker (totalSpinPlus k) ⊓ weightSubspace k 0) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨allUpKet k, hne⟩,
        fun h ↦ ket_ne_zero (fun _ : Fin k ↦ false) (congrArg Subtype.val h)⟩
    omega
  · set d : ℕ := (L - k) / 2 - 1
    have hd_add : d + 1 = (L - k) / 2 := by rw [Nat.even_iff] at he; omega
    have h2d : 2 * d < L := by rw [Nat.even_iff] at he; omega
    have hW : LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id) =
        weightSubspace L (d + 1) := by
      rw [weightSubspace]
      have hC : (2 : ℂ) * ((d + 1 : ℕ) : ℂ) + (k : ℂ) = (L : ℂ) := by
        have hnat : 2 * (d + 1) + k = L := by rw [Nat.even_iff] at he; omega
        exact_mod_cast hnat
      rw [show (L : ℂ) / 2 - ((d + 1 : ℕ) : ℂ) = (k : ℂ) / 2 by linear_combination -hC / 2]
    rw [hW]
    have horth : (LinearMap.range (totalSpinPlusRestrict L d))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro φ hφ
      have hself : ⟪totalSpinMinus L φ.1, totalSpinMinus L φ.1⟫_ℂ = 0 := by
        have h := (Submodule.mem_orthogonal _ _).mp hφ
          ⟨totalSpinPlus L (totalSpinMinus L φ.1),
            totalSpinPlus_mem_weightSubspace (totalSpinMinus_mem_weightSubspace φ.2)⟩
          ⟨⟨totalSpinMinus L φ.1, totalSpinMinus_mem_weightSubspace φ.2⟩, rfl⟩
        simpa [inner_totalSpinPlus_left] using h
      exact Subtype.ext (totalSpinMinus_eq_zero_imp_zero h2d φ.2 (inner_self_eq_zero.mp hself))
    have hrange : Module.finrank ℂ (LinearMap.range (totalSpinPlusRestrict L d)) =
        Module.finrank ℂ (weightSubspace L d) := by
      have h := Submodule.finrank_add_finrank_orthogonal
        (LinearMap.range (totalSpinPlusRestrict L d))
      rw [horth, finrank_bot, add_zero] at h
      exact h
    have hrn := LinearMap.finrank_range_add_finrank_ker (totalSpinPlusRestrict L d)
    rw [hrange, (kerTotalSpinPlusRestrictEquiv L d).finrank_eq, finrank_weightSubspace,
      finrank_weightSubspace] at hrn
    rw [TauCeti.halfCount_eq_choose_sub_choose hlt he, ← hd_add, Nat.add_sub_cancel]
    omega

/-- The spin-singlet subspace $\ker(\mathcal{C}_{\mathrm{tot}})$ coincides with the $k = 0$
highest-weight subspace $\ker(S^+_{\mathrm{tot}}) \cap \ker(S^{(3)}_{\mathrm{tot}})$. -/
theorem ker_casimirOp_eq (L : ℕ) :
    LinearMap.ker (casimirOp L) =
      LinearMap.ker (totalSpinPlus L) ⊓ LinearMap.ker (totalSpinZ L) := by
  ext ψ
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro hC
    have hre : (⟪ψ, casimirOp L ψ⟫_ℂ).re = 0 := by rw [hC, inner_zero_right, Complex.zero_re]
    have hnorm : ∀ v : QubitSpace L, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v ↦ by
      have h : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    rw [casimirOp_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right, inner_add_right,
      ← isSymmetric_totalSpinX L, ← isSymmetric_totalSpinY L, ← isSymmetric_totalSpinZ L,
      Complex.add_re, Complex.add_re, hnorm, hnorm, hnorm] at hre
    have hsq := fun (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) ↦
      (⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
        by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
        by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩ : a ^ 2 = 0 ∧ b ^ 2 = 0 ∧ c ^ 2 = 0)
    obtain ⟨hx, hy, hz⟩ := hsq _ _ _ hre
    exact ⟨by simp [totalSpinPlus_eq, norm_eq_zero.mp (sq_eq_zero_iff.mp hx),
      norm_eq_zero.mp (sq_eq_zero_iff.mp hy)], norm_eq_zero.mp (sq_eq_zero_iff.mp hz)⟩
  · rintro ⟨hp, hz⟩
    rw [casimirOp_eq_z_sq_add_z_add_minus_plus]; simp [hp, hz]

/-- The Hulthén bracket basis of the highest-weight subspace $\ker(S^+_{\mathrm{tot}}) \cap
\ker(S^{(3)}_{\mathrm{tot}} - \frac{k}{2}\mathbbm{1})$ indexed by `TauCeti.HalfDiagram L k`. -/
noncomputable def hulthenHalfBasis {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) :
    Module.Basis (TauCeti.HalfDiagram L k) ℂ
      ↥(LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id)) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun D ↦ ⟨hulthenHalfVec D, hulthenHalfVec_mem_highestWeight D⟩)
    ((linearIndependent_hulthenHalfVec L k).of_comp
      (Submodule.subtype
        (LinearMap.ker (totalSpinPlus L) ⊓
          LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id))))
    (by rw [TauCeti.card_halfDiagram, finrank_highestWeightSubspace hk he])

/-- Evaluation of `hulthenHalfBasis` on a half-diagram recovers `hulthenHalfVec`. -/
@[simp]
lemma hulthenHalfBasis_apply {L k : ℕ} (hk : k ≤ L) (he : Even (L + k))
    (D : TauCeti.HalfDiagram L k) :
    (hulthenHalfBasis hk he D : QubitSpace L) = hulthenHalfVec D := by
  simp [hulthenHalfBasis]

/-- The Hulthén bracket basis of the spin-singlet subspace $\ker(\mathcal{C}_{\mathrm{tot}})$
for even $L$, indexed by `TauCeti.PlanarMatching L` (Section 2, lines 405–432). -/
noncomputable def hulthenSingletBasis {L : ℕ} (hL : Even L) :
    Module.Basis (TauCeti.PlanarMatching L) ℂ (LinearMap.ker (casimirOp L)) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun M ↦ ⟨hulthenSingletVec M, hulthenSingletVec_mem_ker_casimirOp M⟩)
    ((linearIndependent_hulthenSingletVec L).of_comp
      (Submodule.subtype (LinearMap.ker (casimirOp L))))
    (by
      rw [← Fintype.card_congr (TauCeti.HalfDiagram.zeroEquivPlanarMatching L),
        TauCeti.card_halfDiagram, ker_casimirOp_eq]
      have h0 := finrank_highestWeightSubspace (L := L) (k := 0) (Nat.zero_le L) (by simpa using hL)
      have hker : LinearMap.ker (totalSpinZ L - (((0 : ℕ) : ℂ) / 2) • LinearMap.id) =
          LinearMap.ker (totalSpinZ L) := by simp
      rw [hker] at h0
      exact h0.symm)

/-- Evaluation of `hulthenSingletBasis` on a planar matching recovers `hulthenSingletVec`. -/
@[simp]
lemma hulthenSingletBasis_apply {L : ℕ} (hL : Even L) (M : TauCeti.PlanarMatching L) :
    (hulthenSingletBasis hL M : QubitSpace L) = hulthenSingletVec M := by
  simp [hulthenSingletBasis]

end LinearIndependenceAndBasis

/-! ### Symmetry actions on singlet Hulthén bracket vectors -/

section SymmetriesOnSinglets

variable {L : ℕ}

private lemma neg_one_pow_card_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (-1 : ℂ) ^ (s.filter p).card = ∏ a ∈ s, if p a then (-1 : ℂ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma permOp_hulthenSingletVec (σ : Equiv.Perm (Fin L))
    (M M' : TauCeti.PlanarMatching L) (hM : ∀ a, M'.1.val (σ a) = σ (M.1.val a)) :
    permOp σ (hulthenSingletVec M) =
      (-1 : ℂ) ^ (((leftEndpoints ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M)).filter
        fun α ↦ σ (M.1.val α) < σ α).card) • hulthenSingletVec M' := by
  classical
  set D := (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M
  set D' := (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M'
  have hD : D.val = M.1.val := TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val M
  have hD' : D'.val = M'.1.val := TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val M'
  have hinv := M.1.2.involutive
  have hM_symm : ∀ b, M.1.val (σ.symm b) = σ.symm (M'.1.val b) := fun b ↦
    σ.injective (by rw [← hM (σ.symm b), Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hcard : (leftEndpoints D).card = (leftEndpoints D').card := by
    rw [card_leftEndpoints D, card_leftEndpoints D']
  let f : Fin L → Fin L := fun α ↦ if σ α < σ (M.1.val α) then σ α else σ (M.1.val α)
  let g : Fin L → Fin L := fun β ↦ min (σ.symm β) (M.1.val (σ.symm β))
  have hf_mem : ∀ α ∈ leftEndpoints D, f α ∈ leftEndpoints D' := fun α _ ↦ by
    rw [mem_leftEndpoints, hD']
    by_cases hlt : σ α < σ (M.1.val α)
    · simp only [f, ite_eq_left hlt, hM α, hlt]
    · have hgt : σ (M.1.val α) < σ α :=
        lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (M.1.apply_ne α))
      simp only [f, ite_eq_right hlt, hM (M.1.val α), hinv α, hgt]
  have hgf : ∀ α ∈ leftEndpoints D, g (f α) = α := fun α hα ↦ by
    have hltα : α < M.1.val α := by simpa [hD] using (mem_leftEndpoints D α).mp hα
    by_cases hlt : σ α < σ (M.1.val α)
    · simp [g, f, hlt, min_eq_left hltα.le]
    · simp [g, f, hlt, hinv α, min_eq_right hltα.le]
  have hf_surj : ∀ β ∈ leftEndpoints D', ∃ α ∈ leftEndpoints D, f α = β := fun β hβ ↦ by
    have hltβ : β < M'.1.val β := by simpa [hD'] using (mem_leftEndpoints D' β).mp hβ
    have hab : σ.symm β ≠ M.1.val (σ.symm β) := (M.1.apply_ne _).symm
    have hσM : σ (M.1.val (σ.symm β)) = M'.1.val β := by rw [hM_symm β, Equiv.apply_symm_apply]
    rcases lt_or_gt_of_ne hab with h1 | h2
    · exact ⟨σ.symm β, (mem_leftEndpoints D _).mpr (by simpa [hD] using h1),
        by simp [f, hσM, hltβ]⟩
    · refine ⟨M.1.val (σ.symm β), (mem_leftEndpoints D _).mpr (by simpa [hD, hinv] using h2), ?_⟩
      simp [f, hσM, not_lt.mpr hltβ.le]
  have hf_inj : ∀ α₁ ∈ leftEndpoints D, ∀ α₂ ∈ leftEndpoints D, f α₁ = f α₂ → α₁ = α₂ :=
    fun α₁ h1 α₂ h2 heq ↦ by rw [← hgf α₁ h1, heq, hgf α₂ h2]
  ext x
  rw [permOp_apply, PiLp.smul_apply, smul_eq_mul, hulthenSingletVec_apply, hulthenSingletVec_apply]
  dsimp only [Function.comp_apply]
  have hcond : (∀ α, α < M.1.val α → x (σ α) ≠ x (σ (M.1.val α))) ↔
      (∀ β, β < M'.1.val β → x β ≠ x (M'.1.val β)) := by
    constructor
    · intro hx β hβ
      obtain ⟨α, hα, rfl⟩ := hf_surj β ((mem_leftEndpoints D' β).mpr (by simpa [hD'] using hβ))
      have hα' := hx α (by simpa [hD] using (mem_leftEndpoints D α).mp hα)
      by_cases hlt : σ α < σ (M.1.val α)
      · simpa [f, hlt, hM α] using hα'
      · simpa [f, hlt, hM (M.1.val α), hinv α] using hα'.symm
    · intro hx α hα
      have hβ := hf_mem α ((mem_leftEndpoints D α).mpr (by simpa [hD] using hα))
      have hxβ := hx (f α) (by simpa [hD'] using (mem_leftEndpoints D' (f α)).mp hβ)
      by_cases hlt : σ α < σ (M.1.val α)
      · simpa [f, hlt, hM α] using hxβ
      · simpa [f, hlt, hM (M.1.val α), hinv α] using hxβ.symm
  by_cases hx : ∀ β, β < M'.1.val β → x β ≠ x (M'.1.val β)
  · rw [ite_eq_left (hcond.mpr hx), ite_eq_left hx, ← hcard]
    have hprod_bij :
        ((-1 : ℂ) ^ ((leftEndpoints D').filter fun β ↦ x (M'.1.val β) = true).card) =
          ∏ α ∈ leftEndpoints D, if x (M'.1.val (f α)) = true then (-1 : ℂ) else 1 := by
      rw [neg_one_pow_card_filter]
      exact (Finset.prod_bij (fun α _ ↦ f α) hf_mem hf_inj
        (fun β hβ ↦ let ⟨α, hα, h⟩ := hf_surj β hβ; ⟨α, hα, h⟩) fun _ _ ↦ rfl).symm
    have hprod_eq :
        (-1 : ℂ) ^ ((leftEndpoints D).filter fun α ↦ x (σ (M.1.val α)) = true).card =
          (-1 : ℂ) ^ ((leftEndpoints D).filter fun α ↦ σ (M.1.val α) < σ α).card *
            (-1 : ℂ) ^ ((leftEndpoints D').filter fun β ↦ x (M'.1.val β) = true).card := by
      rw [neg_one_pow_card_filter, neg_one_pow_card_filter, hprod_bij, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α hα ↦ ?_
      have hne := hcond.mpr hx α (by simpa [hD] using (mem_leftEndpoints D α).mp hα)
      by_cases hlt : σ α < σ (M.1.val α)
      · simp [f, hlt, not_lt.mpr hlt.le, hM α]
      · have hgt : σ (M.1.val α) < σ α :=
          lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (M.1.apply_ne α))
        simp only [f, ite_eq_right hlt, hgt, ↓reduceIte, hM (M.1.val α), hinv α]
        cases ha : x (σ α) <;> cases hb : x (σ (M.1.val α))
        · exact absurd (ha.trans hb.symm) hne
        · simp
        · simp
        · exact absurd (ha.trans hb.symm) hne
    rw [hprod_eq]; ring
  · rw [ite_eq_right (mt hcond.mp hx), ite_eq_right hx, mul_zero]

/-- Reflection action on singlet Hulthén bracket vectors:
$\mathcal{R}\,\Phi_L(M) = (-1)^{L/2} \Phi_L(\mathrm{reflect}(M))$ (Section 2, lines 487–492). -/
theorem reflectionOp_hulthenSingletVec (hL : Even L) (M : TauCeti.PlanarMatching L) :
    reflectionOp L (hulthenSingletVec M) =
      (-1 : ℂ) ^ (L / 2) • hulthenSingletVec (TauCeti.PlanarMatching.reflect L M) := by
  obtain ⟨m, rfl⟩ := hL
  rw [reflectionOp_def, permOp_hulthenSingletVec Fin.revPerm M
    (TauCeti.PlanarMatching.reflect (m + m) M) fun a ↦ by
      simp]
  congr 2
  have hall : ((leftEndpoints
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching (m + m)).symm M)).filter
      fun α ↦ Fin.revPerm (M.1.val α) < Fin.revPerm α) =
      leftEndpoints ((TauCeti.HalfDiagram.zeroEquivPlanarMatching (m + m)).symm M) := by
    refine Finset.filter_true_of_mem fun α hα ↦ ?_
    have hlt : α < M.1.val α := by
      simpa [TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val] using
        (mem_leftEndpoints _ α).mp hα
    simpa [Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hlt
  rw [hall, card_leftEndpoints]; omega

/-- Translation action on singlet Hulthén bracket vectors for even $L \ge 2$:
$\mathcal{T}\,\Phi_L(M) = -\Phi_L(\mathrm{rotate}^{-1}(M))$ (Section 2, lines 487–492). -/
theorem translationOp_hulthenSingletVec (hL : Even L) (hL2 : 2 ≤ L)
    (M : TauCeti.PlanarMatching L) :
    translationOp L (hulthenSingletVec M) =
      (-1 : ℂ) • hulthenSingletVec ((TauCeti.PlanarMatching.rotate L).symm M) := by
  obtain ⟨m, rfl⟩ := hL
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hM : ∀ a, ((TauCeti.PlanarMatching.rotate ((k + 1) + (k + 1))).symm M).1.val
      ((finRotate ((k + 1) + (k + 1))).symm a) =
      (finRotate ((k + 1) + (k + 1))).symm (M.1.val a) := fun a ↦ by
    rw [TauCeti.PlanarMatching.coe_rotate_symm_apply]
    exact TauCeti.PerfectMatching.congr_val_apply_apply
      (finRotate ((k + 1) + (k + 1))).symm M.1 a
  rw [translationOp_def, permOp_hulthenSingletVec (finRotate ((k + 1) + (k + 1))).symm M
    ((TauCeti.PlanarMatching.rotate ((k + 1) + (k + 1))).symm M) hM]
  set n := (k + 1) + k
  have h0 : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply, finRotate_last]
  have hsucc : ∀ i : Fin n, (finRotate (n + 1)).symm i.succ = i.castSucc := fun i ↦ by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]; rfl
  have hfilt : ((leftEndpoints
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching (n + 1)).symm M)).filter
      fun α ↦ (finRotate (n + 1)).symm (M.1.val α) < (finRotate (n + 1)).symm α) = {0} := by
    ext α
    simp only [Finset.mem_filter, mem_leftEndpoints, Finset.mem_singleton,
      TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val]
    refine α.cases ?_ fun i ↦ ?_
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero (M.1.apply_ne 0)
      simp [← hj, h0, hsucc, Fin.castSucc_lt_last]
    · simp only [Fin.succ_ne_zero, iff_false, not_and, not_lt]
      intro hlt
      have hne : M.1.val i.succ ≠ 0 := fun h ↦ by
        rw [h] at hlt; exact not_lt.mpr (Fin.zero_le _) hlt
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
      rw [← hj, hsucc, hsucc]
      exact Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp (hj.symm ▸ hlt)).le
  have hcard : ((leftEndpoints
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching (n + 1)).symm M)).filter
      fun α ↦ (finRotate (n + 1)).symm (M.1.val α) < (finRotate (n + 1)).symm α).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  change (-1 : ℂ) ^ ((leftEndpoints
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching (n + 1)).symm M)).filter
      fun α ↦ (finRotate (n + 1)).symm (M.1.val α) < (finRotate (n + 1)).symm α).card • _ = _
  rw [hcard, pow_one]

/-- Global spin flip $\mathcal{F} = \exp(i\pi S^{(1)}_{\mathrm{tot}})$ fixes every singlet
Hulthén bracket vector for even $L$. -/
theorem spinFlipOp_hulthenSingletVec (hL : Even L) (M : TauCeti.PlanarMatching L) :
    spinFlipOp L (hulthenSingletVec M) = hulthenSingletVec M := by
  obtain ⟨m, rfl⟩ := hL
  set D := (TauCeti.HalfDiagram.zeroEquivPlanarMatching (m + m)).symm M
  have hcard : (leftEndpoints D).card = m := by have := card_leftEndpoints D; omega
  have hI : Complex.I ^ (m + m) = (-1 : ℂ) ^ m := by rw [← two_mul, pow_mul, Complex.I_sq]
  ext x
  rw [spinFlipOp_apply, hulthenSingletVec_apply, hulthenSingletVec_apply]
  have hcond : (∀ α, α < M.1.val α → (!x α) ≠ !x (M.1.val α)) ↔
      (∀ α, α < M.1.val α → x α ≠ x (M.1.val α)) := by
    constructor <;> intro h α hα <;> have h' := h α hα <;>
      cases hx1 : x α <;> cases hx2 : x (M.1.val α) <;> simp_all
  by_cases hx : ∀ α, α < M.1.val α → x α ≠ x (M.1.val α)
  · rw [ite_eq_left (hcond.mpr hx), ite_eq_left hx, hI]
    set a := ((leftEndpoints D).filter fun α ↦ (!x (M.1.val α)) = true).card
    set b := ((leftEndpoints D).filter fun α ↦ x (M.1.val α) = true).card
    have hab : a + b = m := by
      calc a + b
          = ∑ α ∈ leftEndpoints D,
              ((if (!x (M.1.val α)) = true then 1 else 0) +
                (if x (M.1.val α) = true then 1 else 0)) := by
            dsimp only [a, b]
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        _ = ∑ _α ∈ leftEndpoints D, 1 :=
            Finset.sum_congr rfl fun α _ ↦ by cases x (M.1.val α) <;> simp
        _ = (leftEndpoints D).card := by rw [Finset.card_eq_sum_ones]
        _ = m := hcard
    have hpow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
      rw [← pow_add, show m + a = b + 2 * a by omega, pow_add, pow_mul]; simp
    calc
      (-1 : ℂ) ^ m * (((Real.sqrt 2 : ℂ)⁻¹) ^ (leftEndpoints D).card * (-1 : ℂ) ^ a)
          = ((Real.sqrt 2 : ℂ)⁻¹) ^ (leftEndpoints D).card * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ a) := by
            ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (leftEndpoints D).card * (-1 : ℂ) ^ b := by rw [hpow]
  · rw [ite_eq_right (mt hcond.mp hx), ite_eq_right hx, mul_zero]

/-- Combined action of the shifted reflection-flip symmetry
$U = \mathcal{T}\mathcal{R}\mathcal{F}$ on singlet Hulthén bracket vectors for even $L \ge 2$. -/
theorem shiftedReflectFlipOp_hulthenSingletVec (hL : Even L) (hL2 : 2 ≤ L)
    (M : TauCeti.PlanarMatching L) :
    shiftedReflectFlipOp L (hulthenSingletVec M) =
      (-1 : ℂ) ^ (L / 2 + 1) •
        hulthenSingletVec
          ((TauCeti.PlanarMatching.rotate L).symm (TauCeti.PlanarMatching.reflect L M)) := by
  rw [shiftedReflectFlipOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    spinFlipOp_hulthenSingletVec hL M, reflectionOp_hulthenSingletVec hL M, map_smul,
    translationOp_hulthenSingletVec hL hL2 (TauCeti.PlanarMatching.reflect L M), smul_smul,
    pow_succ]

end SymmetriesOnSinglets

end Papers.arxiv_2307_12773
