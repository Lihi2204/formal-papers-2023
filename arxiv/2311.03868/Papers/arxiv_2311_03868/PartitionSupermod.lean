module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_03868.Rerandomization

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A Supermodular Function on Borel Partitions

This module formalizes the reciprocal-class-size functional
$\psi(\mathcal{P}) = \int_J |\mathcal{P}_x|^{-1}\,d\pi(x)$ on partitions `P : Setoid J` and proves
that $\psi$ is supermodular on Borel partitions with the re-randomizing property on a standard Borel
space with a finite measure.

## Main declarations

- `Papers.arxiv_2311_03868.invClassCard`: reciprocal class cardinality
  $x \mapsto |\mathcal{P}_x|^{-1}$ (`0` on infinite classes), measurability, and integrability.
- `Papers.arxiv_2311_03868.psi`: $\psi(\mathcal{P}) = \int_J |\mathcal{P}_x|^{-1}\,d\pi(x)$,
  bounds, antitonicity, and `Papers.arxiv_2311_03868.psi_finite_uniform`.
- `Papers.arxiv_2311_03868.fin_card_quotient_supermod` and
  `Papers.arxiv_2311_03868.sum_supermod_nonneg_of_finite`: finite quotient supermodularity.
- `Papers.arxiv_2311_03868.psi_supermod`:
  `psi π P + psi π Q ≤ psi π R + psi π (P ⊔ Q)` for Borel partitions `R ≤ P, Q` with `P, Q`
  re-randomizing.

## Source correspondence

Formalizes Section 3 (`SSEC:PART-SUBMOD`) of László Lovász, "The matroid of a graphing"
(`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `EQ:PSI`: `Papers.arxiv_2311_03868.invClassCard`, `Papers.arxiv_2311_03868.psi`.
- `EQ:FIN-P`: `Papers.arxiv_2311_03868.psi_finite_uniform`.
- `LEM:PSI-SUPERMOD`, `EQ:MAIN-SUPER`: `Papers.arxiv_2311_03868.fin_card_quotient_supermod`,
  `Papers.arxiv_2311_03868.psi_supermod`.

## Implementation notes

- `psi_supermod` holds for any finite measure `π` assuming only `IsBorelPartition R`;
  Step $1^\circ$ is applied symmetrically to `Q` and `P`, and Step $3^\circ$ uses dominated
  convergence over `ℕ`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03868

/-! ### Reciprocal equivalence-class cardinality -/

section InvClassCard

variable {J : Type*}

/-- The reciprocal equivalence-class cardinality `|P.equivClass x|⁻¹` of `x : J` under a partition
`P : Setoid J`, taking the value `0` when `P.equivClass x` is infinite. -/
noncomputable def invClassCard (P : Setoid J) (x : J) : ℝ :=
  @ite _ (equivClass P x).Finite (Classical.propDecidable _)
    (((equivClass P x).ncard : ℝ)⁻¹) 0

theorem invClassCard_def (P : Setoid J) (x : J) :
    invClassCard P x =
      @ite _ (equivClass P x).Finite (Classical.propDecidable _)
        (((equivClass P x).ncard : ℝ)⁻¹) 0 := rfl

@[simp, grind =]
theorem invClassCard_of_finite {P : Setoid J} {x : J} (hx : (equivClass P x).Finite) :
    invClassCard P x = ((equivClass P x).ncard : ℝ)⁻¹ := by simp [invClassCard_def, hx]

@[simp, grind =]
theorem invClassCard_of_infinite {P : Setoid J} {x : J} (hx : (equivClass P x).Infinite) :
    invClassCard P x = 0 := by simp [invClassCard_def, hx.not_finite]

/-- `P.invClassCard x` equals `((P.equivClass x).ncard : ℝ)⁻¹` unconditionally. -/
theorem invClassCard_eq_inv_ncard (P : Setoid J) (x : J) :
    invClassCard P x = ((equivClass P x).ncard : ℝ)⁻¹ := by
  by_cases hx : (equivClass P x).Finite
  · exact invClassCard_of_finite hx
  · rw [invClassCard_of_infinite hx, Set.Infinite.ncard hx, Nat.cast_zero, inv_zero]

/-- `P.invClassCard x` is always nonnegative. -/
theorem invClassCard_nonneg (P : Setoid J) (x : J) : 0 ≤ invClassCard P x := by
  rw [invClassCard_eq_inv_ncard]; positivity

/-- `P.invClassCard x` is at most `1`. -/
theorem invClassCard_le_one (P : Setoid J) (x : J) : invClassCard P x ≤ 1 := by
  by_cases hx : (equivClass P x).Finite
  · rw [invClassCard_of_finite hx]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Set.ncard_pos hx).mpr (equivClass_nonempty P x))
  · rw [invClassCard_of_infinite hx]; norm_num

/-- `P.invClassCard x = 1` if and only if `P.equivClass x` is the singleton `{x}`. -/
theorem invClassCard_eq_one_iff {P : Setoid J} {x : J} :
    invClassCard P x = 1 ↔ equivClass P x = {x} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : (equivClass P x).Finite
    · rw [invClassCard_of_finite hx, inv_eq_one] at h
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (by exact_mod_cast h)
      exact (Set.mem_singleton_iff.mp (hy ▸ self_mem_equivClass P x)) ▸ hy
    · rw [invClassCard_of_infinite hx] at h; norm_num at h
  · rw [invClassCard_of_finite (h ▸ Set.finite_singleton x), h, Set.ncard_singleton]; norm_num

/-- If `P.equivClass x` is not the singleton `{x}`, then `P.invClassCard x ≤ 1 / 2`. -/
theorem invClassCard_le_half_of_ne_singleton {P : Setoid J} {x : J}
    (hne : equivClass P x ≠ {x}) : invClassCard P x ≤ 1 / 2 := by
  by_cases hx : (equivClass P x).Finite
  · rw [invClassCard_of_finite hx, one_div]
    have hpos : 0 < (equivClass P x).ncard := (Set.ncard_pos hx).mpr (equivClass_nonempty P x)
    have hne1 : (equivClass P x).ncard ≠ 1 := fun h1 ↦ by
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h1
      exact hne ((Set.mem_singleton_iff.mp (hy ▸ self_mem_equivClass P x)) ▸ hy)
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ (equivClass P x).ncard by omega))
  · rw [invClassCard_of_infinite hx]; norm_num

/-- If `(P.equivClass x).ncard ≥ 2`, then `P.invClassCard x ≤ 1 / 2`. -/
theorem invClassCard_le_half_of_two_le {P : Setoid J} {x : J}
    (h2 : 2 ≤ (equivClass P x).ncard) : invClassCard P x ≤ 1 / 2 := by
  by_cases hx : (equivClass P x).Finite
  · rw [invClassCard_of_finite hx, one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
  · rw [invClassCard_of_infinite hx]; norm_num

/-- Coarsening a partition decreases `invClassCard` pointwise. -/
theorem invClassCard_anti {P Q : Setoid J} (h : P ≤ Q) (x : J) :
    invClassCard Q x ≤ invClassCard P x := by
  by_cases hQ : (equivClass Q x).Finite
  · have hP : (equivClass P x).Finite := hQ.subset (equivClass_mono h x)
    rw [invClassCard_of_finite hQ, invClassCard_of_finite hP]
    have hpos : (0 : ℝ) < ((equivClass P x).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hP).mpr (equivClass_nonempty P x)
    exact inv_anti₀ hpos (by exact_mod_cast Set.ncard_le_ncard (equivClass_mono h x) hQ)
  · rw [invClassCard_of_infinite hQ]; exact invClassCard_nonneg P x

private lemma invClassCard_eq_of_equivClass_eq {P Q : Setoid J} {x : J}
    (h : equivClass P x = equivClass Q x) : invClassCard P x = invClassCard Q x := by
  rw [invClassCard_eq_inv_ncard, invClassCard_eq_inv_ncard, h]

/-- Equivalent elements have the same `invClassCard`. -/
theorem invClassCard_eq_of_rel {P : Setoid J} {x y : J} (hxy : P x y) :
    invClassCard P x = invClassCard P y := by
  rw [invClassCard_eq_inv_ncard, invClassCard_eq_inv_ncard, equivClass_eq_iff.mpr hxy]

/-- On the discrete partition `⊥`, `invClassCard` is identically `1`. -/
@[grind =]
theorem invClassCard_bot (x : J) : invClassCard (⊥ : Setoid J) x = 1 :=
  invClassCard_eq_one_iff.mpr (equivClass_bot x)

/-- Summing `P.invClassCard` over a finite equivalence class of `P` yields `1`. -/
theorem sum_invClassCard_equivClass {P : Setoid J} {x : J} (hx : (equivClass P x).Finite) :
    ∑ y ∈ hx.toFinset, invClassCard P y = 1 := by
  have hcongr : ∀ y ∈ hx.toFinset, invClassCard P y = ((equivClass P x).ncard : ℝ)⁻¹ := by
    intro y hy
    rw [← invClassCard_eq_of_rel (hx.mem_toFinset.mp hy), invClassCard_of_finite hx]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hx]
  exact mul_inv_cancel₀
    (Nat.cast_ne_zero.mpr ((Set.ncard_pos hx).mpr (equivClass_nonempty P x)).ne')

/-- Summing `R.invClassCard` over a finite `R`-saturated set `S` equals `|S ∩ T|` for any
transversal `T` of `R` on `S`. -/
theorem sum_invClassCard_eq_card_transversal {R : Setoid J} {S T : Set J} (hS : S.Finite)
    (hR_sub : ∀ y ∈ S, equivClass R y ⊆ S)
    (hT : ∀ y ∈ S, ∃! t : J, t ∈ T ∧ t ∈ equivClass R y) :
    ∑ y ∈ hS.toFinset, invClassCard R y = ((S ∩ T).ncard : ℝ) := by
  classical
  have hST_fin : (S ∩ T).Finite := hS.subset Set.inter_subset_left
  have hterm : ∀ y ∈ hS.toFinset,
      invClassCard R y = ∑ t ∈ hST_fin.toFinset, if R y t then invClassCard R y else 0 := by
    intro y hy
    obtain ⟨t₀, ⟨ht₀T, ht₀R⟩, huniq⟩ := hT y (hS.mem_toFinset.mp hy)
    have ht₀R' : R y t₀ := ht₀R
    have ht₀ST := hST_fin.mem_toFinset.mpr ⟨hR_sub y (hS.mem_toFinset.mp hy) ht₀R, ht₀T⟩
    rw [Finset.sum_eq_single t₀]
    · simp [ht₀R']
    · intro t ht hne
      simp [show ¬ R y t from fun hyt ↦ hne (huniq t ⟨(hST_fin.mem_toFinset.mp ht).2, hyt⟩)]
    · intro hnot; exact (hnot ht₀ST).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ t ∈ hST_fin.toFinset,
      (∑ y ∈ hS.toFinset, if R y t then invClassCard R y else 0) = 1 := by
    intro t ht
    have htS : t ∈ S := (hST_fin.mem_toFinset.mp ht).1
    have hRt_fin : (equivClass R t).Finite := hS.subset (hR_sub t htS)
    have hfilt : hS.toFinset.filter (fun y ↦ R y t) = hRt_fin.toFinset := by
      ext y; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_equivClass_iff]
      exact ⟨fun h ↦ R.symm' h.2, fun h ↦ ⟨hR_sub t htS h, R.symm' h⟩⟩
    rw [← Finset.sum_filter, hfilt, sum_invClassCard_equivClass hRt_fin]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ hST_fin]

/-- Summing `R.invClassCard` over a finite `R`-saturated set `S` equals the cardinality of the
quotient of `{y : J // y ∈ S}` by `Setoid.comap Subtype.val R`. -/
theorem sum_invClassCard_eq_natCard_quotient {R : Setoid J} {S : Set J} (hS : S.Finite)
    (hR_sub : ∀ y ∈ S, equivClass R y ⊆ S) :
    ∑ y ∈ hS.toFinset, invClassCard R y =
      (Nat.card (Quotient (Setoid.comap (Subtype.val : {z : J // z ∈ S} → J) R)) : ℝ) := by
  classical
  let ι := {z : J // z ∈ S}
  let R' : Setoid ι := Setoid.comap Subtype.val R
  let T : Set J := Set.range (fun c : Quotient R' ↦ (Quotient.out c).1)
  have hT : ∀ y ∈ S, ∃! t : J, t ∈ T ∧ t ∈ equivClass R y := by
    intro y hy
    let c : Quotient R' := Quotient.mk R' ⟨y, hy⟩
    have hrel : R' ⟨y, hy⟩ (Quotient.out c) := Quotient.exact (s := R') (Quotient.out_eq c).symm
    refine ⟨(Quotient.out c).1, ⟨⟨c, rfl⟩, hrel⟩, ?_⟩
    rintro t ⟨⟨c', rfl⟩, hyt⟩
    have hc : c = c' :=
      (Quotient.sound (s := R') (show R' ⟨y, hy⟩ (Quotient.out c') from hyt)).trans
        (Quotient.out_eq c')
    exact congrArg (fun q ↦ (Quotient.out q).1) hc.symm
  rw [sum_invClassCard_eq_card_transversal hS hR_sub hT,
    Set.inter_eq_right.mpr (by rintro _ ⟨c, rfl⟩; exact (Quotient.out c).2)]
  have : Finite ι := hS.to_subtype
  exact congrArg Nat.cast (Set.ncard_range_of_injective fun c₁ c₂ h ↦ by
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂, Subtype.ext h])

end InvClassCard

/-! ### Measurability, integrability, and the functional `Setoid.psi` -/

section Psi

variable {J : Type*} [MeasurableSpace J]

/-- For a Borel partition `P` on a standard Borel space `J`, `P.invClassCard` is measurable. -/
theorem IsBorelPartition.measurable_invClassCard [StandardBorelSpace J] {P : Setoid J}
    (hP : IsBorelPartition P) : Measurable (invClassCard P) := by
  classical
  have hEq : invClassCard P =
      Set.piecewise (finiteClassUnion P) (fun x ↦ ((equivClass P x).ncard : ℝ)⁻¹) (fun _ ↦ 0) := by
    ext x
    by_cases hx : (equivClass P x).Finite
    · simp [Set.piecewise, show x ∈ (finiteClassUnion P) from hx, invClassCard_of_finite hx]
    · simp [Set.piecewise, show x ∉ (finiteClassUnion P) from hx, invClassCard_of_infinite hx]
  rw [hEq]
  exact Measurable.piecewise hP.measurableSet_finiteClassUnion
    (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hP.measurable_ncard_equivClass).inv)
    measurable_const

/-- For a Borel partition `P` on a standard Borel space `J` with a finite measure `π`,
`P.invClassCard` is `π`-integrable. -/
theorem IsBorelPartition.integrable_invClassCard [StandardBorelSpace J] {π : Measure J}
    [IsFiniteMeasure π] {P : Setoid J} (hP : IsBorelPartition P) :
    Integrable (invClassCard P) π := by
  refine Integrable.of_bound hP.measurable_invClassCard.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (invClassCard_nonneg P x)]
  exact invClassCard_le_one P x

/-- The functional `ψ(P) = ∫ x, P.invClassCard x ∂π` measuring the expected reciprocal class size
of a partition `P : Setoid J` with respect to a measure `π`. -/
noncomputable def psi (π : Measure J) (P : Setoid J) : ℝ := ∫ x, invClassCard P x ∂π

theorem psi_def (π : Measure J) (P : Setoid J) : psi π P = ∫ x, invClassCard P x ∂π := rfl

/-- `psi π P` is always nonnegative. -/
theorem psi_nonneg (π : Measure J) (P : Setoid J) : 0 ≤ psi π P :=
  integral_nonneg fun x ↦ invClassCard_nonneg P x

/-- For a probability measure `π`, `psi π P ≤ 1`. -/
theorem psi_le_one (π : Measure J) [IsProbabilityMeasure π] (P : Setoid J) : psi π P ≤ 1 := by
  by_cases hint : Integrable (invClassCard P) π
  · exact (integral_mono hint (integrable_const 1) (invClassCard_le_one P)).trans_eq (by simp)
  · rw [psi_def, integral_undef hint]; norm_num

@[simp, grind =]
theorem psi_bot (π : Measure J) [IsProbabilityMeasure π] : psi π (⊥ : Setoid J) = 1 := by
  simp [psi_def]

/-- Coarsening a Borel partition on a standard Borel space with a finite measure decreases `psi`. -/
theorem psi_anti [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π] {P Q : Setoid J}
    (h : P ≤ Q) (hP : IsBorelPartition P) (hQ : IsBorelPartition Q) :
    psi π Q ≤ psi π P :=
  integral_mono hQ.integrable_invClassCard hP.integrable_invClassCard (invClassCard_anti h)

/-- On a finite space endowed with the normalized counting measure, `psi` equals the ratio
of the number of equivalence classes to the cardinality of the space. -/
theorem psi_finite_uniform {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Setoid V) :
    psi ((Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count) P =
      (Nat.card (Quotient P) : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rw [psi_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_fintype Integrable.of_finite]
  simp_rw [show ∀ x : V, (Measure.count : Measure V).real {x} = 1 from fun _ ↦ by
    simp [Measure.real], one_smul]
  have huniv : (Set.univ : Set V).Finite := Set.finite_univ
  rw [show ∑ x : V, invClassCard P x = ∑ x ∈ huniv.toFinset, invClassCard P x by
      rw [Set.Finite.toFinset_univ],
    sum_invClassCard_eq_natCard_quotient huniv (fun _ _ ↦ Set.subset_univ _)]
  let e : Quotient (Setoid.comap (Subtype.val : {z : V // z ∈ (Set.univ : Set V)} → V) P) ≃
      Quotient P :=
    { toFun := Quotient.lift (fun z ↦ Quotient.mk P z.1) fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ ⟨x, trivial⟩) fun _ _ h ↦ Quotient.sound h
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [Nat.card_congr e, div_eq_inv_mul]

end Psi

/-! ### Finite partition supermodularity -/

section FiniteSupermod

variable {V : Type*}

private lemma comap_sup_on_saturated {P Q : Setoid V} {Z : Set V}
    (hZ : ∀ u v : V, (P ⊔ Q) u v → u ∈ Z → v ∈ Z) {a b : {z : V // z ∈ Z}}
    (hab : (P ⊔ Q) a.1 b.1) :
    (Setoid.comap (Subtype.val : {z : V // z ∈ Z} → V) P ⊔
      Setoid.comap (Subtype.val : {z : V // z ∈ Z} → V) Q) a b := by
  let P' := Setoid.comap (Subtype.val : {z : V // z ∈ Z} → V) P
  let Q' := Setoid.comap (Subtype.val : {z : V // z ∈ Z} → V) Q
  rw [Setoid.sup_eq_eqvGen] at hab
  have hlift : ∀ {u v : V}, Relation.EqvGen (fun s t ↦ P s t ∨ Q s t) u v →
      ∀ (hu : u ∈ Z) (hv : v ∈ Z), (P' ⊔ Q') ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | rel s t hst =>
      intro hs ht
      exact hst.elim (fun h ↦ (le_sup_left : P' ≤ P' ⊔ Q') h)
        (fun h ↦ (le_sup_right : Q' ≤ P' ⊔ Q') h)
    | refl s => intro hs _; exact (P' ⊔ Q').refl' ⟨s, hs⟩
    | symm s t _ ih => intro hs ht; exact (P' ⊔ Q').symm' (ih ht hs)
    | trans s t w hst _ ih1 ih2 =>
      intro hs hw
      have hst_sup : (P ⊔ Q) s t := by rw [Setoid.sup_eq_eqvGen]; exact hst
      exact (P' ⊔ Q').trans' (ih1 hs (hZ s t hst_sup hs)) (ih2 (hZ s t hst_sup hs) hw)
  exact hlift hab a.2 b.2

/-- Adding one undirected edge `(u₀, v₀)` to a setoid `C` decreases the number of quotient classes
by at most `1`. -/
private lemma card_quotient_le_add_edge {α : Type*} [Finite α] (C : Setoid α) (u₀ v₀ : α) :
    let edge (a b : α) : Prop := C a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)
    Nat.card (Quotient C) ≤
      Nat.card (Quotient (⟨Relation.EqvGen edge, Relation.EqvGen.is_equivalence _⟩ : Setoid α)) +
        1 := by
  classical
  intro edge
  let C₂ : Setoid α := ⟨Relation.EqvGen edge, Relation.EqvGen.is_equivalence _⟩
  let _ : Fintype (Quotient C) := Fintype.ofFinite _
  let _ : Fintype (Quotient C₂) := Fintype.ofFinite _
  let q : Quotient C → Quotient C₂ :=
    Quotient.lift (Quotient.mk C₂) fun _ _ h ↦ Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h))
  let cL : Quotient C := Quotient.mk C u₀
  let cR : Quotient C := Quotient.mk C v₀
  have haux : ∀ {x y : α}, Relation.EqvGen edge x y →
      Quotient.mk C x = Quotient.mk C y ∨
        (Quotient.mk C x = cL ∧ Quotient.mk C y = cR) ∨
        (Quotient.mk C x = cR ∧ Quotient.mk C y = cL) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      rcases h with hC | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Quotient.sound hC)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      exact ih.elim (Or.inl ∘ Eq.symm) fun h ↦
        h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨h2, h1⟩)) (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inl ⟨h2, h1⟩))
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h3.symm.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h4⟩)
      · exact Or.inl (h1.trans h4.symm)
      · exact Or.inr (Or.inr ⟨h1, h3.symm.trans h2⟩)
      · exact Or.inl (h1.trans h4.symm)
      · exact Or.inr (Or.inr ⟨h1, h4⟩)
  have hfiber : ∀ x₁ x₂ : Quotient C, q x₁ = q x₂ →
      x₁ = x₂ ∨ (x₁ = cL ∧ x₂ = cR) ∨ (x₁ = cR ∧ x₂ = cL) := fun x₁ x₂ ↦
    Quotient.inductionOn₂ x₁ x₂ fun _ _ h ↦ haux (Quotient.exact h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  by_cases hLR : cL = cR
  · refine (Fintype.card_le_of_injective q fun x₁ x₂ hq ↦ ?_).trans (Nat.le_succ _)
    rcases hfiber x₁ x₂ hq with heq | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact heq
    · exact hx1.trans (hLR.trans hx2.symm)
    · exact hx1.trans (hLR.symm.trans hx2.symm)
  · let f : Quotient C → Option (Quotient C₂) := fun x ↦ if x = cR then none else some (q x)
    refine (Fintype.card_le_of_injective f fun x₁ x₂ hf ↦ ?_).trans_eq (Fintype.card_option)
    dsimp only [f] at hf
    by_cases h1 : x₁ = cR <;> by_cases h2 : x₂ = cR
    · exact h1.trans h2.symm
    · have hc := congrArg Option.isSome hf
      simp only [h1, h2, ↓reduceIte, Option.isSome_none, Option.isSome_some] at hc; cases hc
    · have hc := congrArg Option.isSome hf
      simp only [h1, h2, ↓reduceIte, Option.isSome_some, Option.isSome_none] at hc; cases hc
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hf
      rcases hfiber x₁ x₂ hf with heq | ⟨_, hx2⟩ | ⟨hx1, _⟩
      · exact heq
      · exact (h2 hx2).elim
      · exact (h1 hx1).elim

/-- For two partitions `P` and `Q` of a finite nonempty type `V` with `P ⊔ Q = ⊤`, the number of
`(P ⊓ Q)`-classes satisfies `|V / P| + |V / Q| ≤ |V / (P ⊓ Q)| + 1`. -/
private lemma card_quotient_sup_top_le [Finite V] [Nonempty V] (P Q : Setoid V)
    (hsup : P ⊔ Q = ⊤) :
    Nat.card (Quotient P) + Nat.card (Quotient Q) ≤ Nat.card (Quotient (P ⊓ Q)) + 1 := by
  classical
  let α := Quotient P ⊕ Quotient Q
  let β := Quotient (P ⊓ Q)
  let instFβ : Fintype β := Fintype.ofFinite _
  let leftEnd : β → α :=
    Quotient.lift (fun v ↦ Sum.inl (Quotient.mk P v)) fun _ _ h ↦
      congrArg Sum.inl (Quotient.sound h.1)
  let rightEnd : β → α :=
    Quotient.lift (fun v ↦ Sum.inr (Quotient.mk Q v)) fun _ _ h ↦
      congrArg Sum.inr (Quotient.sound h.2)
  let edgeRel (E : Finset β) (a b : α) : Prop :=
    ∃ e ∈ E, (a = leftEnd e ∧ b = rightEnd e) ∨ (a = rightEnd e ∧ b = leftEnd e)
  let compSet (E : Finset β) : Setoid α :=
    ⟨Relation.EqvGen (edgeRel E), Relation.EqvGen.is_equivalence _⟩
  have hind : ∀ E : Finset β, Nat.card α ≤ Nat.card (Quotient (compSet E)) + E.card := by
    intro E; induction E using Finset.induction_on with
    | empty =>
      have hbot : compSet ∅ = ⊥ := by
        ext a b; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.EqvGen.refl a⟩
        induction h with
        | rel _ _ h => obtain ⟨_, he, _⟩ := h; exact (Finset.notMem_empty _ he).elim
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have heq : Quotient (compSet ∅) ≃ α :=
        { toFun := Quotient.lift id fun _ _ h ↦ by rwa [hbot] at h
          invFun := Quotient.mk _
          left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Finset.card_empty, add_zero]
    | @insert e E he ih =>
      let edge' (a b : α) : Prop :=
        (compSet E) a b ∨ (a = leftEnd e ∧ b = rightEnd e) ∨ (a = rightEnd e ∧ b = leftEnd e)
      have heq_ins : compSet (insert e E) =
          ⟨Relation.EqvGen edge', Relation.EqvGen.is_equivalence _⟩ := by
        ext a b; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · induction h with
          | rel x y hxy =>
            obtain ⟨e', he', hend⟩ := hxy
            exact (Finset.mem_insert.mp he').elim
              (fun h ↦ Relation.EqvGen.rel _ _ (Or.inr (h ▸ hend)))
              fun heE ↦ Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ ⟨e', heE, hend⟩))
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        · induction h with
          | rel x y hxy =>
            exact hxy.elim
              (Relation.EqvGen.mono (r := edgeRel E) (p := edgeRel (insert e E))
                (fun _ _ ⟨e', he', h'⟩ ↦ ⟨e', Finset.mem_insert_of_mem he', h'⟩) x y)
              fun hend ↦ Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e E, hend⟩
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      have hst :
          Nat.card (Quotient (compSet E)) ≤ Nat.card (Quotient (compSet (insert e E))) + 1 := by
        rw [heq_ins]; exact card_quotient_le_add_edge (compSet E) (leftEnd e) (rightEnd e)
      rw [Finset.card_insert_of_notMem he]; omega
  have hfull := hind Finset.univ
  have hconn : ∀ a b : α, (compSet Finset.univ) a b := by
    let C := compSet Finset.univ
    have hsame : ∀ v : V, C (Sum.inl (Quotient.mk P v)) (Sum.inr (Quotient.mk Q v)) := fun v ↦
      Relation.EqvGen.rel _ _ ⟨Quotient.mk (P ⊓ Q) v, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have hverts : ∀ u v : V, C (Sum.inl (Quotient.mk P u)) (Sum.inl (Quotient.mk P v)) := by
      intro u v
      have hrel : (P ⊔ Q) u v := by rw [hsup]; trivial
      rw [Setoid.sup_eq_eqvGen] at hrel
      induction hrel with
      | rel x y hxy =>
        rcases hxy with hP | hQ
        · exact (congrArg Sum.inl (Quotient.sound hP)) ▸ C.refl' _
        · exact C.trans' (hsame x) ((congrArg Sum.inr (Quotient.sound hQ)) ▸ C.symm' (hsame y))
      | refl _ => exact C.refl' _
      | symm _ _ _ ih => exact C.symm' ih
      | trans _ _ _ _ _ ih1 ih2 => exact C.trans' ih1 ih2
    intro a b
    rcases a with p | q <;> rcases b with p' | q'
    · exact Quotient.inductionOn₂ p p' hverts
    · exact Quotient.inductionOn₂ p q' fun u v ↦ C.trans' (hverts u v) (hsame v)
    · exact Quotient.inductionOn₂ q p' fun u v ↦ C.trans' (C.symm' (hsame u)) (hverts u v)
    · exact Quotient.inductionOn₂ q q' fun u v ↦
        C.trans' (C.symm' (hsame u)) (C.trans' (hverts u v) (hsame v))
  have hcard1 : Nat.card (Quotient (compSet Finset.univ)) = 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let _ : Unique (Quotient (compSet Finset.univ)) :=
      { default := Quotient.mk _ (Sum.inl (Quotient.mk P v₀))
        uniq := fun q ↦ Quotient.inductionOn q fun a ↦ Quotient.sound (hconn a _) }
    exact Nat.card_unique
  have hα : Nat.card α = Nat.card (Quotient P) + Nat.card (Quotient Q) := Nat.card_sum
  have hβ : (@Finset.univ β instFβ).card = Nat.card (Quotient (P ⊓ Q)) := by
    rw [Finset.card_univ, ← @Nat.card_eq_fintype_card β instFβ]
  omega

/-- Supermodularity of the number of equivalence classes for partitions of a finite type `V`:
`|V / P| + |V / Q| ≤ |V / (P ⊓ Q)| + |V / (P ⊔ Q)|`. -/
theorem fin_card_quotient_supermod [Finite V] (P Q : Setoid V) :
    Nat.card (Quotient P) + Nat.card (Quotient Q) ≤
      Nat.card (Quotient (P ⊓ Q)) + Nat.card (Quotient (P ⊔ Q)) := by
  classical
  let _ : Fintype (Quotient (P ⊔ Q)) := Fintype.ofFinite _
  have hdecomp : ∀ (S : Setoid V), S ≤ P ⊔ Q →
      Nat.card (Quotient S) =
        ∑ c : Quotient (P ⊔ Q),
          Nat.card (Quotient (Setoid.comap
            (Subtype.val : {v : V // Quotient.mk (P ⊔ Q) v = c} → V) S)) := by
    intro S hS
    let f : Quotient S → Quotient (P ⊔ Q) :=
      Quotient.lift (Quotient.mk (P ⊔ Q)) fun _ _ h ↦ Quotient.sound (hS h)
    let e : Quotient S ≃ Σ c : Quotient (P ⊔ Q), {q : Quotient S // f q = c} :=
      (Equiv.sigmaFiberEquiv f).symm
    have hfib : ∀ c : Quotient (P ⊔ Q), {q : Quotient S // f q = c} ≃
        Quotient (Setoid.comap (Subtype.val : {v : V // Quotient.mk (P ⊔ Q) v = c} → V) S) := by
      intro c
      let g : Quotient (Setoid.comap (Subtype.val : {v : V // Quotient.mk (P ⊔ Q) v = c} → V) S) →
          {q : Quotient S // f q = c} :=
        Quotient.lift (fun z ↦ ⟨Quotient.mk S z.1, z.2⟩) fun _ _ h ↦ Subtype.ext (Quotient.sound h)
      refine Equiv.symm (Equiv.ofBijective g ⟨?_, ?_⟩)
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
        exact Quotient.sound
          (show S z₁.1 z₂.1 from Quotient.exact (s := S) (congrArg Subtype.val hz))
      · rintro ⟨q, hq⟩; induction q using Quotient.inductionOn with | h v =>
          exact ⟨Quotient.mk _ ⟨v, hq⟩, rfl⟩
    rw [Nat.card_congr (e.trans (Equiv.sigmaCongrRight hfib)), Nat.card_sigma]
  rw [hdecomp P le_sup_left, hdecomp Q le_sup_right,
    hdecomp (P ⊓ Q) (inf_le_left.trans le_sup_left), ← Finset.sum_add_distrib,
    Nat.card_eq_fintype_card (α := Quotient (P ⊔ Q)),
    show Fintype.card (Quotient (P ⊔ Q)) = ∑ _c : Quotient (P ⊔ Q), 1 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ Quotient.inductionOn c fun v₀ ↦ ?_
  let Z : Set V := {v : V | Quotient.mk (P ⊔ Q) v = Quotient.mk (P ⊔ Q) v₀}
  let ι := {v : V // v ∈ Z}
  have _ : Nonempty ι := ⟨⟨v₀, rfl⟩⟩
  refine card_quotient_sup_top_le (Setoid.comap Subtype.val P) (Setoid.comap Subtype.val Q) ?_
  ext a b; have htop : (⊤ : Setoid ι) a b := trivial; simp only [htop, iff_true]
  exact comap_sup_on_saturated (Z := Z) (fun _ _ h hu ↦ (Quotient.sound h).symm.trans hu)
    (Quotient.exact (s := P ⊔ Q) (a.2.trans b.2.symm))

/-- On any finite `(P ⊔ Q)`-class `Z`, whenever `R ≤ P` and `R ≤ Q`, the supermodularity integrand
`R.invClassCard + (P ⊔ Q).invClassCard - P.invClassCard - Q.invClassCard` has nonnegative sum over
`Z`. -/
theorem sum_supermod_nonneg_of_finite {P Q R : Setoid V} (hRP : R ≤ P) (hRQ : R ≤ Q)
    {x : V} (hx : (equivClass (P ⊔ Q) x).Finite) :
    0 ≤ ∑ y ∈ hx.toFinset,
      (invClassCard R y + invClassCard (P ⊔ Q) y - invClassCard P y - invClassCard Q y) := by
  classical
  let Z := equivClass (P ⊔ Q) x
  have hsub : ∀ {S : Setoid V}, S ≤ P ⊔ Q → ∀ y ∈ Z, equivClass S y ⊆ Z := fun hS y hy ↦
    (equivClass_mono hS y).trans (equivClass_eq_iff.mpr ((P ⊔ Q).symm' hy)).subset
  let ι := {z : V // z ∈ Z}
  have _ : Finite ι := hx.to_subtype
  have _ : Nonempty ι := ⟨⟨x, self_mem_equivClass (P ⊔ Q) x⟩⟩
  let P' : Setoid ι := Setoid.comap Subtype.val P
  let Q' : Setoid ι := Setoid.comap Subtype.val Q
  let R' : Setoid ι := Setoid.comap Subtype.val R
  have hPQ_card : Nat.card (Quotient P') + Nat.card (Quotient Q') ≤
      Nat.card (Quotient (P' ⊓ Q')) + 1 := by
    refine card_quotient_sup_top_le P' Q' ?_
    ext a b; have htop : (⊤ : Setoid ι) a b := trivial; simp only [htop, iff_true]
    exact comap_sup_on_saturated (fun _ _ h hu ↦ (P ⊔ Q).trans' hu h)
      ((P ⊔ Q).trans' ((P ⊔ Q).symm' a.2) b.2)
  have hinf_le_R : Nat.card (Quotient (P' ⊓ Q')) ≤ Nat.card (Quotient R') :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk (P' ⊓ Q')) fun _ _ h ↦ Quotient.sound ⟨hRP h, hRQ h⟩)
      fun q ↦ Quotient.inductionOn q fun a ↦ ⟨Quotient.mk R' a, rfl⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_invClassCard_eq_natCard_quotient hx (hsub (hRP.trans le_sup_left)),
    sum_invClassCard_eq_natCard_quotient hx (hsub le_sup_left),
    sum_invClassCard_eq_natCard_quotient hx (hsub le_sup_right), sum_invClassCard_equivClass hx]
  have hreal : (Nat.card (Quotient P') : ℝ) + (Nat.card (Quotient Q') : ℝ) ≤
      (Nat.card (Quotient R') : ℝ) + 1 := by
    exact_mod_cast (hPQ_card.trans (Nat.add_le_add_right hinf_le_R 1))
  linarith

end FiniteSupermod

/-! ### Partition splitting helpers and supermodularity of `Setoid.psi` -/

section SplitHelpers

variable {J : Type*}

private def splitFiniteBy (Q : Setoid J) (A : Set J) : Setoid J where
  r x y := Q x y ∧ ((equivClass Q x).Infinite ∨ x = y ∨ (x ∈ A ∧ y ∈ A))
  iseqv :=
    { refl := fun x ↦ ⟨Q.refl' x, Or.inr (Or.inl rfl)⟩
      symm := fun {x y} ⟨hxy, h⟩ ↦ ⟨Q.symm' hxy, h.elim
        (fun hinf ↦ Or.inl ((equivClass_eq_iff.mpr hxy) ▸ hinf))
        fun h' ↦ h'.elim (Or.inr ∘ Or.inl ∘ Eq.symm) fun ⟨hx, hy⟩ ↦ Or.inr (Or.inr ⟨hy, hx⟩)⟩
      trans := fun {x y z} ⟨hxy, h1⟩ ⟨hyz, h2⟩ ↦ ⟨Q.trans' hxy hyz, by
        rcases h1 with hinf | rfl | ⟨hxA, hyA⟩
        · exact Or.inl hinf
        · exact h2
        · exact h2.elim (fun hinf ↦ Or.inl ((equivClass_eq_iff.mpr (Q.symm' hxy)) ▸ hinf))
            fun h' ↦ h'.elim (fun heq ↦ Or.inr (Or.inr ⟨hxA, heq ▸ hyA⟩))
              fun ⟨_, hzA⟩ ↦ Or.inr (Or.inr ⟨hxA, hzA⟩)⟩ }

private lemma splitFiniteBy_le (Q : Setoid J) (A : Set J) : splitFiniteBy Q A ≤ Q := fun _ _ h ↦ h.1

private lemma equivClass_splitFiniteBy_of_infinite (Q : Setoid J) (A : Set J) {x : J}
    (hx : (equivClass Q x).Infinite) : equivClass (splitFiniteBy Q A) x = equivClass Q x :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, Or.inl hx⟩⟩

private lemma equivClass_splitFiniteBy_of_finite_mem (Q : Setoid J) (A : Set J) {x : J}
    (hx : (equivClass Q x).Finite) (hxA : x ∈ A) :
    equivClass (splitFiniteBy Q A) x = equivClass Q x ∩ A := by
  ext y; simp only [mem_equivClass_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨hxy, h⟩ ↦ h.elim (fun hi ↦ (hi hx).elim)
      fun h' ↦ h'.elim (fun heq ↦ heq ▸ ⟨Q.refl' x, hxA⟩) fun ⟨_, hyA⟩ ↦ ⟨hxy, hyA⟩,
    fun ⟨hxy, hyA⟩ ↦ ⟨hxy, Or.inr (Or.inr ⟨hxA, hyA⟩)⟩⟩

private lemma equivClass_splitFiniteBy_of_finite_notMem (Q : Setoid J) (A : Set J) {x : J}
    (hx : (equivClass Q x).Finite) (hxA : x ∉ A) :
    equivClass (splitFiniteBy Q A) x = {x} := by
  ext y; simp only [mem_equivClass_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun hi ↦ (hi hx).elim)
      fun h' ↦ h'.elim Eq.symm fun ⟨hxA', _⟩ ↦ (hxA hxA').elim, ?_⟩
  rintro rfl; exact ⟨Q.refl' y, Or.inr (Or.inl rfl)⟩

private lemma finiteClassUnion_splitFiniteBy (Q : Setoid J) (A : Set J) :
    finiteClassUnion (splitFiniteBy Q A) = finiteClassUnion Q := by
  ext x; simp only [mem_finiteClassUnion_iff]
  exact ⟨fun hf ↦ by by_contra hi; exact hi ((equivClass_splitFiniteBy_of_infinite Q A hi) ▸ hf),
    fun hfin ↦ hfin.subset (equivClass_mono (splitFiniteBy_le Q A) x)⟩

private def splitOnSet (R : Setoid J) (U : Set J) : Setoid J where
  r x y := R x y ∧ (x = y ∨ (x ∉ U ∧ y ∉ U))
  iseqv :=
    { refl := fun x ↦ ⟨R.refl' x, Or.inl rfl⟩
      symm := fun {_ _} ⟨hxy, h⟩ ↦
        ⟨R.symm' hxy, h.elim (Or.inl ∘ Eq.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩⟩
      trans := fun {_ _ _} ⟨hxy, h1⟩ ⟨hyz, h2⟩ ↦ ⟨R.trans' hxy hyz,
        h1.elim (fun heq ↦ heq ▸ h2) fun ⟨hx, hy⟩ ↦
          h2.elim (fun heq ↦ Or.inr ⟨hx, heq ▸ hy⟩) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩ }

private lemma splitOnSet_le (R : Setoid J) (U : Set J) : splitOnSet R U ≤ R := fun _ _ h ↦ h.1

private lemma equivClass_splitOnSet_of_mem (R : Setoid J) (U : Set J) {x : J} (hx : x ∈ U) :
    equivClass (splitOnSet R U) x = {x} := by
  ext y; simp only [mem_equivClass_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim Eq.symm fun ⟨hx', _⟩ ↦ (hx' hx).elim,
    fun h ↦ by subst h; exact ⟨R.refl' y, Or.inl rfl⟩⟩

private lemma equivClass_splitOnSet_of_notMem (R : Setoid J) {U : Set J}
    (hU : ∀ x y : J, R x y → x ∈ U → y ∈ U) {x : J} (hx : x ∉ U) :
    equivClass (splitOnSet R U) x = equivClass R x := by
  ext y; simp only [mem_equivClass_iff]
  exact ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, Or.inr ⟨hx, fun hy ↦ hx (hU y x (R.symm' hxy) hy)⟩⟩⟩

private lemma sum_invClassCard_splitFiniteBy_of_nonempty {Q : Setoid J} {A : Set J} {x : J}
    (hx : (equivClass Q x).Finite) (hne : (equivClass Q x ∩ A).Nonempty) :
    ∑ y ∈ hx.toFinset, invClassCard (splitFiniteBy Q A) y =
      ((equivClass Q x \ A).ncard : ℝ) + 1 := by
  classical
  have hA_fin : (equivClass Q x ∩ A).Finite := hx.subset Set.inter_subset_left
  have hdiff_fin : (equivClass Q x \ A).Finite := hx.subset Set.sdiff_subset
  have hpart : hx.toFinset = hA_fin.toFinset ∪ hdiff_fin.toFinset := by
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint hA_fin.toFinset hdiff_fin.toFinset :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (hdiff_fin.mem_toFinset.mp hy2).2 (hA_fin.mem_toFinset.mp hy1).2
  rw [hpart, Finset.sum_union hdisj]
  have hsumA : ∑ y ∈ hA_fin.toFinset, invClassCard (splitFiniteBy Q A) y = 1 := by
    have hcongr : ∀ y ∈ hA_fin.toFinset,
        invClassCard (splitFiniteBy Q A) y = ((equivClass Q x ∩ A).ncard : ℝ)⁻¹ := by
      intro y hy
      obtain ⟨hxy, hyA⟩ := hA_fin.mem_toFinset.mp hy
      have hcls : equivClass (splitFiniteBy Q A) y = equivClass Q x ∩ A := by
        rw [equivClass_splitFiniteBy_of_finite_mem Q A ((equivClass_eq_iff.mpr hxy) ▸ hx) hyA,
          equivClass_eq_iff.mpr (Q.symm' hxy)]
      rw [invClassCard_of_finite (hcls ▸ hA_fin), hcls]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hA_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ((Set.ncard_pos hA_fin).mpr hne).ne')
  have hsumD : ∑ y ∈ hdiff_fin.toFinset, invClassCard (splitFiniteBy Q A) y =
      ((equivClass Q x \ A).ncard : ℝ) := by
    have hcongr : ∀ y ∈ hdiff_fin.toFinset, invClassCard (splitFiniteBy Q A) y = 1 := fun y hy ↦ by
      obtain ⟨hxy, hyA⟩ := hdiff_fin.mem_toFinset.mp hy
      exact invClassCard_eq_one_iff.mpr
        (equivClass_splitFiniteBy_of_finite_notMem Q A ((equivClass_eq_iff.mpr hxy) ▸ hx) hyA)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ hdiff_fin]
  rw [hsumA, hsumD, add_comm]

private lemma equivClass_sup_singleton_of_singletons {P Q : Setoid J} {x : J}
    (hP : equivClass P x = {x}) (hQ : equivClass Q x = {x}) :
    equivClass (P ⊔ Q) x = {x} := by
  refine Set.Subset.antisymm (fun y hxy ↦ ?_)
    (Set.singleton_subset_iff.mpr (self_mem_equivClass (P ⊔ Q) x))
  rw [mem_equivClass_iff, Setoid.sup_eq_eqvGen] at hxy
  have haux : ∀ {u v : J}, Relation.EqvGen (fun a b ↦ P a b ∨ Q a b) u v → (u = x ↔ v = x) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      rcases hab with hPab | hQab
      · exact ⟨fun h ↦ by subst h; exact Set.mem_singleton_iff.mp (hP ▸ hPab),
          fun h ↦ by subst h; exact Set.mem_singleton_iff.mp (hP ▸ P.symm' hPab)⟩
      · exact ⟨fun h ↦ by subst h; exact Set.mem_singleton_iff.mp (hQ ▸ hQab),
          fun h ↦ by subst h; exact Set.mem_singleton_iff.mp (hQ ▸ Q.symm' hQab)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact Set.mem_singleton_iff.mpr ((haux hxy).mp rfl)

private lemma eq_of_rel_of_singleton_equivClass {P : Setoid J} {a b : J}
    (ha : equivClass P a = {a}) (hab : P a b) : b = a := by
  have hmem : b ∈ equivClass P a := hab
  rwa [ha, Set.mem_singleton_iff] at hmem

private lemma sup_equivClass_eq_of_subset_P_singletons {P Q : Setoid J} {S : Set J}
    (hS : ∀ z : J, z ∈ S ↔ equivClass P z = {z}) {x : J} (hsub : equivClass Q x ⊆ S) :
    equivClass (P ⊔ Q) x = equivClass Q x := by
  refine Set.Subset.antisymm (fun y hxy ↦ ?_) (equivClass_mono le_sup_right x)
  rw [mem_equivClass_iff, Setoid.sup_eq_eqvGen] at hxy
  have haux : ∀ {u v : J}, Relation.EqvGen (fun a b ↦ P a b ∨ Q a b) u v →
      (u ∈ equivClass Q x ↔ v ∈ equivClass Q x) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      rcases hab with hPab | hQab
      · exact ⟨fun ha ↦ (eq_of_rel_of_singleton_equivClass ((hS a).mp (hsub ha)) hPab) ▸ ha,
          fun hb ↦ (eq_of_rel_of_singleton_equivClass ((hS b).mp (hsub hb)) (P.symm' hPab)) ▸ hb⟩
      · exact ⟨fun ha ↦ Q.trans' ha hQab, fun hb ↦ Q.trans' hb (Q.symm' hQab)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (haux hxy).mp (self_mem_equivClass Q x)

private lemma sup_splitFiniteBy_compl_singletons {P Q : Setoid J}
    {S : Set J} (hS : ∀ z : J, z ∈ S ↔ equivClass P z = {z}) :
    ∀ {u v : J}, (P ⊔ Q) u v → u ∉ S → v ∉ S → (P ⊔ splitFiniteBy Q Sᶜ) u v := by
  let Q' := splitFiniteBy Q Sᶜ
  have hlift : ∀ {u v : J}, Relation.EqvGen (fun a b ↦ P a b ∨ Q a b) u v →
      (u ∉ S → v ∉ S → (P ⊔ Q') u v) ∧
      (u ∉ S → v ∈ S → ∃ w, w ∉ S ∧ (P ⊔ Q') u w ∧ Q w v) ∧
      (u ∈ S → v ∉ S → ∃ w, w ∉ S ∧ Q u w ∧ (P ⊔ Q') w v) ∧
      (u ∈ S → v ∈ S → Q u v ∨ ∃ w₁ w₂, w₁ ∉ S ∧ w₂ ∉ S ∧ Q u w₁ ∧ (P ⊔ Q') w₁ w₂ ∧ Q w₂ v) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      rcases hab with hPab | hQab
      · refine ⟨fun _ _ ↦ (le_sup_left : P ≤ P ⊔ Q') hPab,
          fun ha hb ↦
            (ha ((eq_of_rel_of_singleton_equivClass ((hS b).mp hb) (P.symm' hPab)) ▸ hb)).elim,
          fun ha hb ↦ (hb ((eq_of_rel_of_singleton_equivClass ((hS a).mp ha) hPab) ▸ ha)).elim,
          fun ha _ ↦ Or.inl ((eq_of_rel_of_singleton_equivClass ((hS a).mp ha) hPab) ▸ Q.refl' a)⟩
      · exact ⟨fun ha hb ↦ (le_sup_right : Q' ≤ P ⊔ Q') ⟨hQab, Or.inr (Or.inr ⟨ha, hb⟩)⟩,
          fun ha _ ↦ ⟨a, ha, (P ⊔ Q').refl' a, hQab⟩,
          fun _ hb ↦ ⟨b, hb, hQab, (P ⊔ Q').refl' b⟩, fun _ _ ↦ Or.inl hQab⟩
    | refl a =>
      exact ⟨fun _ _ ↦ (P ⊔ Q').refl' a, fun ha ha' ↦ (ha ha').elim,
        fun ha ha' ↦ (ha' ha).elim, fun _ _ ↦ Or.inl (Q.refl' a)⟩
    | symm a b _ ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      exact ⟨fun hb ha ↦ (P ⊔ Q').symm' (h1 ha hb),
        fun hb ha ↦ let ⟨w, hw, hQw, hPw⟩ := h3 ha hb; ⟨w, hw, (P ⊔ Q').symm' hPw, Q.symm' hQw⟩,
        fun hb ha ↦ let ⟨w, hw, hPw, hQw⟩ := h2 ha hb; ⟨w, hw, Q.symm' hQw, (P ⊔ Q').symm' hPw⟩,
        fun hb ha ↦ (h4 ha hb).elim (Or.inl ∘ Q.symm') fun ⟨w₁, w₂, hw1, hw2, hQ1, hP12, hQ2⟩ ↦
          Or.inr ⟨w₂, w₁, hw2, hw1, Q.symm' hQ2, (P ⊔ Q').symm' hP12, Q.symm' hQ1⟩⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨a1, a2, a3, a4⟩ := ih1; obtain ⟨b1, b2, b3, b4⟩ := ih2
      have hbr : ∀ {w₁ w₂ : J}, w₁ ∉ S → w₂ ∉ S → Q w₁ b → Q b w₂ → (P ⊔ Q') w₁ w₂ :=
        fun hw1 hw2 h1 h2 ↦ (le_sup_right : Q' ≤ P ⊔ Q')
          ⟨Q.trans' h1 h2, Or.inr (Or.inr ⟨hw1, hw2⟩)⟩
      by_cases hb : b ∈ S
      · refine ⟨fun ha hc ↦ ?_, fun ha hc ↦ ?_, fun ha hc ↦ ?_, fun ha hc ↦ ?_⟩
        · obtain ⟨w₁, hw1, h1, h2⟩ := a2 ha hb; obtain ⟨w₂, hw2, h3, h4⟩ := b3 hb hc
          exact (P ⊔ Q').trans' ((P ⊔ Q').trans' h1 (hbr hw1 hw2 h2 h3)) h4
        · obtain ⟨w₁, hw1, h1, h2⟩ := a2 ha hb
          exact (b4 hb hc).elim (fun hQ ↦ ⟨w₁, hw1, h1, Q.trans' h2 hQ⟩)
            fun ⟨w₂, w₃, hw2, hw3, h3, h4, h5⟩ ↦
              ⟨w₃, hw3, (P ⊔ Q').trans' ((P ⊔ Q').trans' h1 (hbr hw1 hw2 h2 h3)) h4, h5⟩
        · obtain ⟨w₂, hw2, h3, h4⟩ := b3 hb hc
          exact (a4 ha hb).elim (fun hQ ↦ ⟨w₂, hw2, Q.trans' hQ h3, h4⟩)
            fun ⟨w₀, w₁, hw0, hw1, h0, h1, h2⟩ ↦
              ⟨w₀, hw0, h0, (P ⊔ Q').trans' ((P ⊔ Q').trans' h1 (hbr hw1 hw2 h2 h3)) h4⟩
        · exact (a4 ha hb).elim
            (fun hQa ↦ (b4 hb hc).elim (fun hQb ↦ Or.inl (Q.trans' hQa hQb))
              fun ⟨w₂, w₃, hw2, hw3, h3, h4, h5⟩ ↦
                Or.inr ⟨w₂, w₃, hw2, hw3, Q.trans' hQa h3, h4, h5⟩)
            fun ⟨w₀, w₁, hw0, hw1, h0, h1, h2⟩ ↦ (b4 hb hc).elim
              (fun hQb ↦ Or.inr ⟨w₀, w₁, hw0, hw1, h0, h1, Q.trans' h2 hQb⟩)
              fun ⟨w₂, w₃, hw2, hw3, h3, h4, h5⟩ ↦ Or.inr ⟨w₀, w₃, hw0, hw3, h0,
                (P ⊔ Q').trans' ((P ⊔ Q').trans' h1 (hbr hw1 hw2 h2 h3)) h4, h5⟩
      · exact ⟨fun ha hc ↦ (P ⊔ Q').trans' (a1 ha hb) (b1 hb hc),
          fun ha hc ↦ let ⟨w, hw, h1, h2⟩ := b2 hb hc; ⟨w, hw, (P ⊔ Q').trans' (a1 ha hb) h1, h2⟩,
          fun ha hc ↦ let ⟨w, hw, h1, h2⟩ := a3 ha hb; ⟨w, hw, h1, (P ⊔ Q').trans' h2 (b1 hb hc)⟩,
          fun ha hc ↦ let ⟨w₁, hw1, h1, h2⟩ := a3 ha hb; let ⟨w₂, hw2, h3, h4⟩ := b2 hb hc
            Or.inr ⟨w₁, w₂, hw1, hw2, h1, (P ⊔ Q').trans' h2 h3, h4⟩⟩
  intro u v huv hu hv; rw [Setoid.sup_eq_eqvGen] at huv; exact (hlift huv).1 hu hv

private lemma exists_stabilize_antitone_equivClass (seq : ℕ → Setoid J)
    (hanti : ∀ n, seq (n + 1) ≤ seq n)
    (hfin_eq : ∀ n, finiteClassUnion (seq n) = finiteClassUnion (seq 0)) (x : J) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((equivClass (seq n) x).Infinite ∧ (equivClass (seq N) x).Infinite) ∨
        equivClass (seq n) x = equivClass (seq N) x := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → seq n ≤ seq m := fun {_ _} hmn ↦ by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact (hanti k).trans ih
  by_cases hx0 : (equivClass (seq 0) x).Finite
  · have hfin_all : ∀ n, (equivClass (seq n) x).Finite := fun n ↦
      hx0.subset (equivClass_mono (hmono (Nat.zero_le n)) x)
    have hne : (Set.range fun n ↦ (equivClass (seq n) x).ncard).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.sInf_mem hne
    refine ⟨N, fun n hn ↦ Or.inr ?_⟩
    have hN' : (equivClass (seq N) x).ncard =
        sInf (Set.range fun k ↦ (equivClass (seq k) x).ncard) := hN
    exact Set.eq_of_subset_of_ncard_le (equivClass_mono (hmono hn) x)
      (hN' ▸ Nat.sInf_le ⟨n, rfl⟩) (hfin_all N)
  · refine ⟨0, fun n _ ↦ Or.inl ⟨fun hfin_n ↦ ?_, hx0⟩⟩
    have hmem : x ∈ finiteClassUnion (seq n) := hfin_n
    rw [hfin_eq n] at hmem; exact hx0 hmem

private lemma invClassCard_eq_of_stabilized (seq : ℕ → Setoid J) {x : J} {n₀ n N : ℕ}
    (h1 : ((equivClass (seq n) x).Infinite ∧ (equivClass (seq n₀) x).Infinite) ∨
      equivClass (seq n) x = equivClass (seq n₀) x)
    (h2 : ((equivClass (seq N) x).Infinite ∧ (equivClass (seq n₀) x).Infinite) ∨
      equivClass (seq N) x = equivClass (seq n₀) x) :
    invClassCard (seq n) x = invClassCard (seq N) x := by
  rcases h1 with ⟨hinf1, hinf0⟩ | heq1 <;> rcases h2 with ⟨hinf2, hinf0'⟩ | heq2
  · rw [invClassCard_of_infinite hinf1, invClassCard_of_infinite hinf2]
  · rw [invClassCard_of_infinite hinf1, invClassCard_of_infinite (heq2.symm ▸ hinf0)]
  · rw [invClassCard_of_infinite (heq1.symm ▸ hinf0'), invClassCard_of_infinite hinf2]
  · exact invClassCard_eq_of_equivClass_eq (heq1.trans heq2.symm)

end SplitHelpers

/-! ### Supermodularity of `Setoid.psi` (`LEM:PSI-SUPERMOD`) -/

section PsiSupermod

variable {J : Type*} [MeasurableSpace J]

private lemma isBorelPartition_splitFiniteBy [StandardBorelSpace J] {Q : Setoid J} {A : Set J}
    (hQ : IsBorelPartition Q) (hA : MeasurableSet A) :
    IsBorelPartition (splitFiniteBy Q A) := by
  classical
  intro B hB
  have hfin : MeasurableSet (finiteClassUnion Q) := hQ.measurableSet_finiteClassUnion
  have hEq : saturation (splitFiniteBy Q A) B =
      saturation Q (B ∩ (finiteClassUnion Q)ᶜ) ∪
        (saturation Q (B ∩ finiteClassUnion Q ∩ A) ∩ A) ∪
        ((B ∩ finiteClassUnion Q) \ A) := by
    ext y; simp only [mem_saturation_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      mem_finiteClassUnion_iff, Set.mem_sdiff]
    refine ⟨fun ⟨x, hxB, hxy, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hinf | rfl | ⟨hxA, hyA⟩
      · exact Or.inl (Or.inl ⟨x, ⟨hxB, hinf⟩, hxy⟩)
      · exact if hy : (equivClass Q x).Finite then
          if hxA : x ∈ A then Or.inl (Or.inr ⟨⟨x, ⟨⟨hxB, hy⟩, hxA⟩, Q.refl' x⟩, hxA⟩)
          else Or.inr ⟨⟨hxB, hy⟩, hxA⟩
        else Or.inl (Or.inl ⟨x, ⟨hxB, hy⟩, Q.refl' x⟩)
      · exact if hx : (equivClass Q x).Finite then
          Or.inl (Or.inr ⟨⟨x, ⟨⟨hxB, hx⟩, hxA⟩, hxy⟩, hyA⟩)
        else Or.inl (Or.inl ⟨x, ⟨hxB, hx⟩, hxy⟩)
    · rcases h with (⟨x, ⟨hxB, hinf⟩, hxy⟩ | ⟨⟨x, ⟨⟨hxB, _⟩, hxA⟩, hxy⟩, hyA⟩) | ⟨⟨hyB, _⟩, _⟩
      · exact ⟨x, hxB, hxy, Or.inl hinf⟩
      · exact ⟨x, hxB, hxy, Or.inr (Or.inr ⟨hxA, hyA⟩)⟩
      · exact ⟨y, hyB, Q.refl' y, Or.inr (Or.inl rfl)⟩
  rw [hEq]
  exact ((hQ _ (hB.inter hfin.compl)).union
    ((hQ _ ((hB.inter hfin).inter hA)).inter hA)).union ((hB.inter hfin).diff hA)

private lemma isBorelPartition_splitOnSet {R : Setoid J} {U : Set J} (hR : IsBorelPartition R)
    (hU_meas : MeasurableSet U) (hU_sat : ∀ x y : J, R x y → x ∈ U → y ∈ U) :
    IsBorelPartition (splitOnSet R U) := by
  classical
  intro B hB
  have hEq : saturation (splitOnSet R U) B = saturation R (B \ U) ∪ (B ∩ U) := by
    ext y; simp only [mem_saturation_iff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨x, hxB, hxy, h⟩ ↦ h.elim
        (fun heq ↦ heq ▸ if hxU : x ∈ U then Or.inr ⟨hxB, hxU⟩
          else Or.inl ⟨x, ⟨hxB, hxU⟩, R.refl' x⟩)
        fun ⟨hxU, _⟩ ↦ Or.inl ⟨x, ⟨hxB, hxU⟩, hxy⟩,
      fun h ↦ h.elim
        (fun ⟨x, ⟨hxB, hxU⟩, hxy⟩ ↦
          ⟨x, hxB, hxy, Or.inr ⟨hxU, fun hyU ↦ hxU (hU_sat y x (R.symm' hxy) hyU)⟩⟩)
        fun ⟨hyB, _⟩ ↦ ⟨y, hyB, R.refl' y, Or.inl rfl⟩⟩
  rw [hEq]; exact (hR _ (hB.diff hU_meas)).union (hB.inter hU_meas)

private lemma integral_supermod_eq [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {P Q R S : Setoid J} (hP : IsBorelPartition P) (hQ : IsBorelPartition Q)
    (hR : IsBorelPartition R) (hS : IsBorelPartition S) :
    ∫ x, (invClassCard R x + invClassCard S x - invClassCard P x - invClassCard Q x) ∂π =
      psi π R + psi π S - psi π P - psi π Q := by
  have h1 : Integrable (fun x ↦ invClassCard R x + invClassCard S x) π :=
    hR.integrable_invClassCard.add hS.integrable_invClassCard
  have h2 : Integrable (fun x ↦ invClassCard R x + invClassCard S x - invClassCard P x) π :=
    h1.sub hP.integrable_invClassCard
  rw [integral_sub h2 hQ.integrable_invClassCard, integral_sub h1 hP.integrable_invClassCard,
    integral_add hR.integrable_invClassCard hS.integrable_invClassCard]; rfl

private lemma integral_diff_diff_eq [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {A B C D : Setoid J} (hA : IsBorelPartition A) (hB : IsBorelPartition B)
    (hC : IsBorelPartition C) (hD : IsBorelPartition D) :
    ∫ x, ((invClassCard A x - invClassCard B x) - (invClassCard C x - invClassCard D x)) ∂π =
      (psi π A - psi π B) - (psi π C - psi π D) := by
  have h1 : Integrable (fun x ↦ invClassCard A x - invClassCard B x) π :=
    hA.integrable_invClassCard.sub hB.integrable_invClassCard
  have h2 : Integrable (fun x ↦ invClassCard C x - invClassCard D x) π :=
    hC.integrable_invClassCard.sub hD.integrable_invClassCard
  rw [integral_sub h1 h2, integral_sub hA.integrable_invClassCard hB.integrable_invClassCard,
    integral_sub hC.integrable_invClassCard hD.integrable_invClassCard]; rfl

private lemma psi_supermod_step1_right [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {P Q R : Setoid J} (hQ : IsBorelPartition Q) (hR : IsBorelPartition R)
    (hrrQ : HasRerandomizingProperty Q π) (hRP : R ≤ P) (hRQ : R ≤ Q) :
    ∃ (Q' R' : Setoid J),
      IsBorelPartition Q' ∧ IsBorelPartition R' ∧ HasRerandomizingProperty Q' π ∧
      R' ≤ P ∧ R' ≤ Q' ∧ P ⊔ Q' = P ⊔ Q ∧ (finiteClassUnion Q') = finiteClassUnion Q ∧
      (∀ x ∈ finiteClassUnion Q, equivClass R' x = {x}) ∧
      (∀ x : J, equivClass R x = {x} → equivClass R' x = {x}) ∧
      psi π R' + psi π (P ⊔ Q') - psi π P - psi π Q' =
        psi π R + psi π (P ⊔ Q) - psi π P - psi π Q := by
  obtain ⟨S, hS⟩ := hR.exists_isFiniteClassRep
  let Q' : Setoid J := splitFiniteBy Q S
  let R' : Setoid J := splitOnSet R (finiteClassUnion Q)
  have hQ'_borel : IsBorelPartition Q' := isBorelPartition_splitFiniteBy hQ hS.measurableSet
  have hQfin_Rsat : ∀ x y : J, R x y → x ∈ finiteClassUnion Q → y ∈ finiteClassUnion Q := by
    intro x y hxy hx; change (equivClass Q y).Finite; rwa [← equivClass_eq_iff.mpr (hRQ hxy)]
  have hR'_borel : IsBorelPartition R' :=
    isBorelPartition_splitOnSet hR hQ.measurableSet_finiteClassUnion hQfin_Rsat
  have hrrQ' : HasRerandomizingProperty Q' π :=
    hasRerandomizingProperty_of_split_finite hQ hQ'_borel (splitFiniteBy_le Q S)
      (fun x hx ↦ equivClass_splitFiniteBy_of_infinite Q S hx) hrrQ
  have hR'P : R' ≤ P := (splitOnSet_le R _).trans hRP
  have hR'Q' : R' ≤ Q' := fun x y ⟨hRxy, h⟩ ↦
    h.elim (fun heq ↦ heq ▸ Q'.refl' x) fun ⟨hx, _⟩ ↦ ⟨hRQ hRxy, Or.inl hx⟩
  have hsup_eq : P ⊔ Q' = P ⊔ Q := by
    refine le_antisymm (sup_le le_sup_left ((splitFiniteBy_le Q S).trans le_sup_right))
      (sup_le le_sup_left fun x y hQxy ↦ ?_)
    by_cases hx : (equivClass Q x).Finite
    · have hy : (equivClass Q y).Finite := (equivClass_eq_iff.mpr hQxy) ▸ hx
      obtain ⟨sx, ⟨hsxS, hRsx⟩, _⟩ :=
        hS.existsUnique_mem_equivClass (hx.subset (equivClass_mono hRQ x))
      obtain ⟨sy, ⟨hsyS, hRsy⟩, _⟩ :=
        hS.existsUnique_mem_equivClass (hy.subset (equivClass_mono hRQ y))
      exact (P ⊔ Q').trans' ((P ⊔ Q').trans' ((le_sup_left : P ≤ P ⊔ Q') (hRP hRsx))
        ((le_sup_right : Q' ≤ P ⊔ Q')
          ⟨Q.trans' (Q.symm' (hRQ hRsx)) (Q.trans' hQxy (hRQ hRsy)), Or.inr (Or.inr ⟨hsxS, hsyS⟩)⟩))
        ((le_sup_left : P ≤ P ⊔ Q') (hRP (R.symm' hRsy)))
    · exact (le_sup_right : Q' ≤ P ⊔ Q') ⟨hQxy, Or.inl hx⟩
  let g : J → ℝ := fun x ↦
    (invClassCard R' x - invClassCard Q' x) - (invClassCard R x - invClassCard Q x)
  have hg_int : Integrable g π :=
    (hR'_borel.integrable_invClassCard.sub hQ'_borel.integrable_invClassCard).sub
      (hR.integrable_invClassCard.sub hQ.integrable_invClassCard)
  have hg_zero : ∫ x, g x ∂π = 0 := by
    refine integral_eq_zero_of_hasRerandomizingProperty hQ hrrQ hg_int (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · have hR'inv : invClassCard R' x = invClassCard R x :=
        invClassCard_eq_of_equivClass_eq (equivClass_splitOnSet_of_notMem R hQfin_Rsat hx)
      have hQ'inv : invClassCard Q' x = invClassCard Q x :=
        invClassCard_eq_of_equivClass_eq (equivClass_splitFiniteBy_of_infinite Q S hx)
      simp only [g, hR'inv, hQ'inv, sub_self]
    · simp only [g, Finset.sum_sub_distrib]
      have hsumR' : ∑ y ∈ hx.toFinset, invClassCard R' y = ((equivClass Q x).ncard : ℝ) := by
        have hcongr : ∀ y ∈ hx.toFinset, invClassCard R' y = 1 := fun y hy ↦ by
          have hy_fin : y ∈ finiteClassUnion Q := by
            change (equivClass Q y).Finite; rwa [← equivClass_eq_iff.mpr (hx.mem_toFinset.mp hy)]
          exact invClassCard_eq_one_iff.mpr (equivClass_splitOnSet_of_mem R _ hy_fin)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
          Set.ncard_eq_toFinset_card _ hx]
      have hne : (equivClass Q x ∩ S).Nonempty :=
        let ⟨sx, ⟨hsxS, hRsx⟩, _⟩ :=
          hS.existsUnique_mem_equivClass (hx.subset (equivClass_mono hRQ x))
        ⟨sx, hRQ hRsx, hsxS⟩
      have hsumR : ∑ y ∈ hx.toFinset, invClassCard R y = ((equivClass Q x ∩ S).ncard : ℝ) :=
        sum_invClassCard_eq_card_transversal hx
          (fun y hy ↦ (equivClass_mono hRQ y).trans (equivClass_eq_iff.mpr (Q.symm' hy)).subset)
          (fun y hy ↦ hS.existsUnique_mem_equivClass
            (hx.subset ((equivClass_mono hRQ y).trans (equivClass_eq_iff.mpr (Q.symm' hy)).subset)))
      have hcard_real : ((equivClass Q x ∩ S).ncard : ℝ) + ((equivClass Q x \ S).ncard : ℝ) =
          ((equivClass Q x).ncard : ℝ) := by
        exact_mod_cast Set.ncard_inter_add_ncard_sdiff_eq_ncard (equivClass Q x) S hx
      rw [hsumR', sum_invClassCard_splitFiniteBy_of_nonempty hx hne, hsumR,
        sum_invClassCard_equivClass hx]; linarith
  have hpsi_eq := (integral_diff_diff_eq hR'_borel hQ'_borel hR hQ).symm.trans hg_zero
  exact ⟨Q', R', hQ'_borel, hR'_borel, hrrQ', hR'P, hR'Q', hsup_eq,
    finiteClassUnion_splitFiniteBy Q S, fun x hx ↦ equivClass_splitOnSet_of_mem R _ hx,
    fun x hx ↦ Set.Subset.antisymm ((equivClass_mono (splitOnSet_le R _) x).trans_eq hx)
      (Set.singleton_subset_iff.mpr (self_mem_equivClass R' x)), by rw [hsup_eq]; linarith⟩

private lemma psi_supermod_step2 [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {P Q R : Setoid J} (hP : IsBorelPartition P) (hQ : IsBorelPartition Q) (hR : IsBorelPartition R)
    (hrrP : HasRerandomizingProperty P π) (hrrQ : HasRerandomizingProperty Q π)
    (hRP : R ≤ P) (hRQ : R ≤ Q)
    (hR_sing : ∀ x ∈ finiteClassUnion P ∪ finiteClassUnion Q, equivClass R x = {x}) :
    ∃ (P' Q' : Setoid J),
      IsBorelPartition P' ∧ IsBorelPartition Q' ∧
      HasRerandomizingProperty P' π ∧ HasRerandomizingProperty Q' π ∧
      R ≤ P' ∧ R ≤ Q' ∧
      (∀ x ∈ finiteClassUnion P' ∪ finiteClassUnion Q', equivClass R x = {x}) ∧
      (∀ x : J, (equivClass (P' ⊔ Q') x).Infinite ∨ equivClass (P' ⊔ Q') x = {x}) ∧
      psi π R + psi π (P' ⊔ Q') - psi π P' - psi π Q' ≤
        psi π R + psi π (P ⊔ Q) - psi π P - psi π Q := by
  let Z : Set J := finiteClassUnion (P ⊔ Q)
  have hsup_borel : IsBorelPartition (P ⊔ Q) := isBorelPartition_sup hP hQ
  have hZ_sup_sat : ∀ x y : J, (P ⊔ Q) x y → x ∈ Z → y ∈ Z := by
    intro x y hxy hx; change (equivClass (P ⊔ Q) y).Finite; rwa [← equivClass_eq_iff.mpr hxy]
  have hZ_Psat : ∀ x y : J, P x y → x ∈ Z → y ∈ Z := fun x y hxy ↦
    hZ_sup_sat x y ((le_sup_left : P ≤ P ⊔ Q) hxy)
  have hZ_Qsat : ∀ x y : J, Q x y → x ∈ Z → y ∈ Z := fun x y hxy ↦
    hZ_sup_sat x y ((le_sup_right : Q ≤ P ⊔ Q) hxy)
  let P' : Setoid J := splitOnSet P Z
  let Q' : Setoid J := splitOnSet Q Z
  have hP'_borel : IsBorelPartition P' :=
    isBorelPartition_splitOnSet hP hsup_borel.measurableSet_finiteClassUnion hZ_Psat
  have hQ'_borel : IsBorelPartition Q' :=
    isBorelPartition_splitOnSet hQ hsup_borel.measurableSet_finiteClassUnion hZ_Qsat
  have hrrP' : HasRerandomizingProperty P' π :=
    hasRerandomizingProperty_of_split_finite hP hP'_borel (splitOnSet_le P Z)
      (fun x hx ↦ equivClass_splitOnSet_of_notMem P hZ_Psat fun hxZ ↦
        hx (hxZ.subset (equivClass_mono le_sup_left x))) hrrP
  have hrrQ' : HasRerandomizingProperty Q' π :=
    hasRerandomizingProperty_of_split_finite hQ hQ'_borel (splitOnSet_le Q Z)
      (fun x hx ↦ equivClass_splitOnSet_of_notMem Q hZ_Qsat fun hxZ ↦
        hx (hxZ.subset (equivClass_mono le_sup_right x))) hrrQ
  have hRP' : R ≤ P' := fun x y hRxy ↦ by
    by_cases hxZ : x ∈ Z
    · have hxy := eq_of_rel_of_singleton_equivClass
        (hR_sing x (Or.inl (hxZ.subset (equivClass_mono le_sup_left x)))) hRxy
      subst hxy; exact P'.refl' y
    · exact ⟨hRP hRxy, Or.inr ⟨hxZ, fun hyZ ↦ hxZ (hZ_Psat y x (P.symm' (hRP hRxy)) hyZ)⟩⟩
  have hRQ' : R ≤ Q' := fun x y hRxy ↦ by
    by_cases hxZ : x ∈ Z
    · have hxy := eq_of_rel_of_singleton_equivClass
        (hR_sing x (Or.inr (hxZ.subset (equivClass_mono le_sup_right x)))) hRxy
      subst hxy; exact Q'.refl' y
    · exact ⟨hRQ hRxy, Or.inr ⟨hxZ, fun hyZ ↦ hxZ (hZ_Qsat y x (Q.symm' (hRQ hRxy)) hyZ)⟩⟩
  have hsup'_eq : P' ⊔ Q' = splitOnSet (P ⊔ Q) Z := by
    refine le_antisymm
      (sup_le (fun _ _ ⟨h, h'⟩ ↦ ⟨(le_sup_left : P ≤ P ⊔ Q) h, h'⟩)
        (fun _ _ ⟨h, h'⟩ ↦ ⟨(le_sup_right : Q ≤ P ⊔ Q) h, h'⟩))
      (fun x y ⟨hxy, h⟩ ↦ h.elim (fun heq ↦ heq ▸ (P' ⊔ Q').refl' x) fun ⟨hxZ, _⟩ ↦ ?_)
    rw [Setoid.sup_eq_eqvGen] at hxy
    have hlift : ∀ {u v : J}, Relation.EqvGen (fun s t ↦ P s t ∨ Q s t) u v →
        u ∉ Z → (P' ⊔ Q') u v := by
      intro u v huv
      induction huv with
      | rel s t hst =>
        intro hs
        exact hst.elim
          (fun h ↦ (le_sup_left : P' ≤ P' ⊔ Q')
            ⟨h, Or.inr ⟨hs, fun htZ ↦ hs (hZ_Psat t s (P.symm' h) htZ)⟩⟩)
          (fun h ↦ (le_sup_right : Q' ≤ P' ⊔ Q')
            ⟨h, Or.inr ⟨hs, fun htZ ↦ hs (hZ_Qsat t s (Q.symm' h) htZ)⟩⟩)
      | refl s => intro _; exact (P' ⊔ Q').refl' s
      | symm s t hst ih =>
        intro ht
        have hst_sup : (P ⊔ Q) s t := by rw [Setoid.sup_eq_eqvGen]; exact hst
        exact (P' ⊔ Q').symm' (ih fun hsZ ↦ ht (hZ_sup_sat s t hst_sup hsZ))
      | trans s t w hst _ ih1 ih2 =>
        intro hs
        have hst_sup : (P ⊔ Q) s t := by rw [Setoid.sup_eq_eqvGen]; exact hst
        exact (P' ⊔ Q').trans' (ih1 hs)
          (ih2 fun htZ ↦ hs (hZ_sup_sat t s ((P ⊔ Q).symm' hst_sup) htZ))
    exact hlift hxy hxZ
  have hP'fin_sub : finiteClassUnion P' ⊆ finiteClassUnion P := fun x hx ↦ by
    by_cases hxZ : x ∈ Z
    · exact hxZ.subset (equivClass_mono le_sup_left x)
    · rwa [mem_finiteClassUnion_iff, equivClass_splitOnSet_of_notMem P hZ_Psat hxZ] at hx
  have hQ'fin_sub : finiteClassUnion Q' ⊆ finiteClassUnion Q := fun x hx ↦ by
    by_cases hxZ : x ∈ Z
    · exact hxZ.subset (equivClass_mono le_sup_right x)
    · rwa [mem_finiteClassUnion_iff, equivClass_splitOnSet_of_notMem Q hZ_Qsat hxZ] at hx
  have hsup'_dich : ∀ x : J, (equivClass (P' ⊔ Q') x).Infinite ∨ equivClass (P' ⊔ Q') x = {x} := by
    intro x; rw [hsup'_eq]
    by_cases hxZ : x ∈ Z
    · exact Or.inr (equivClass_splitOnSet_of_mem (P ⊔ Q) Z hxZ)
    · exact Or.inl (by rw [equivClass_splitOnSet_of_notMem (P ⊔ Q) hZ_sup_sat hxZ]; exact hxZ)
  have hsup'_b : IsBorelPartition (P' ⊔ Q') := isBorelPartition_sup hP'_borel hQ'_borel
  have hrrSup : HasRerandomizingProperty (P ⊔ Q) π := hasRerandomizingProperty_sup hP hQ hrrP hrrQ
  let f : J → ℝ := fun x ↦
    invClassCard R x + invClassCard (P ⊔ Q) x - invClassCard P x - invClassCard Q x
  let f' : J → ℝ := fun x ↦
    invClassCard R x + invClassCard (P' ⊔ Q') x - invClassCard P' x - invClassCard Q' x
  have hf_int : Integrable f π :=
    ((hR.integrable_invClassCard.add hsup_borel.integrable_invClassCard).sub
      hP.integrable_invClassCard).sub hQ.integrable_invClassCard
  have hf'_int : Integrable f' π :=
    ((hR.integrable_invClassCard.add hsup'_b.integrable_invClassCard).sub
      hP'_borel.integrable_invClassCard).sub hQ'_borel.integrable_invClassCard
  have hdiff_nonneg : 0 ≤ ∫ x, (f x - f' x) ∂π := by
    have hinv := hrrSup.integral_rerandMeasure_eq hsup_borel (hf_int.sub hf'_int)
    change ∫ x, (∫ y, (f y - f' y) ∂rerandMeasure (P ⊔ Q) x) ∂π = ∫ x, (f x - f' x) ∂π at hinv
    rw [← hinv]
    refine integral_nonneg fun x ↦ ?_
    change 0 ≤ ∫ y, (f y - f' y) ∂rerandMeasure (P ⊔ Q) x
    by_cases hx : (equivClass (P ⊔ Q) x).Finite
    · rw [integral_rerandMeasure_of_finite hx, smul_eq_mul]
      refine mul_nonneg (by positivity) ?_
      have hf'_zero : ∀ y ∈ hx.toFinset, f' y = 0 := fun y hy ↦ by
        have hyZ : y ∈ Z := by
          change (equivClass (P ⊔ Q) y).Finite
          rwa [← equivClass_eq_iff.mpr (hx.mem_toFinset.mp hy)]
        have hRy : invClassCard R y = 1 := invClassCard_eq_one_iff.mpr
          (hR_sing y (Or.inl (hyZ.subset (equivClass_mono le_sup_left y))))
        have hP'y := invClassCard_eq_one_iff.mpr (equivClass_splitOnSet_of_mem P Z hyZ)
        have hQ'y := invClassCard_eq_one_iff.mpr (equivClass_splitOnSet_of_mem Q Z hyZ)
        have hSy : invClassCard (P' ⊔ Q') y = 1 := invClassCard_eq_one_iff.mpr
          (by rw [hsup'_eq]; exact equivClass_splitOnSet_of_mem (P ⊔ Q) Z hyZ)
        dsimp only [f', P', Q']; linarith
      rw [Finset.sum_congr rfl fun y hy ↦ by rw [hf'_zero y hy, sub_zero]]
      exact sum_supermod_nonneg_of_finite hRP hRQ hx
    · rw [integral_rerandMeasure_of_infinite hx (fun y ↦ f y - f' y)]
      have hxZ : x ∉ Z := hx
      have hPinv := invClassCard_eq_of_equivClass_eq (equivClass_splitOnSet_of_notMem P hZ_Psat hxZ)
      have hQinv := invClassCard_eq_of_equivClass_eq (equivClass_splitOnSet_of_notMem Q hZ_Qsat hxZ)
      have hSinv := invClassCard_eq_of_equivClass_eq (P := P' ⊔ Q') (Q := P ⊔ Q) (by
        rw [hsup'_eq]; exact equivClass_splitOnSet_of_notMem (P ⊔ Q) hZ_sup_sat hxZ)
      dsimp only [f, f']; linarith
  have hf_val := integral_supermod_eq (π := π) hP hQ hR hsup_borel
  have hf'_val := integral_supermod_eq (π := π) hP'_borel hQ'_borel hR hsup'_b
  rw [integral_sub hf_int hf'_int] at hdiff_nonneg
  exact ⟨P', Q', hP'_borel, hQ'_borel, hrrP', hrrQ', hRP', hRQ',
    fun x hx ↦ hR_sing x (hx.elim (fun h ↦ Or.inl (hP'fin_sub h)) (fun h ↦ Or.inr (hQ'fin_sub h))),
    hsup'_dich, by linarith⟩

private lemma psi_supermod_step3_right [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {P Q R : Setoid J} (hP : IsBorelPartition P) (hQ : IsBorelPartition Q)
    (hrrQ : HasRerandomizingProperty Q π) (hRQ : R ≤ Q)
    (hR_sing : ∀ x ∈ finiteClassUnion P ∪ finiteClassUnion Q, equivClass R x = {x})
    (hsup_dich : ∀ x : J, (equivClass (P ⊔ Q) x).Infinite ∨ equivClass (P ⊔ Q) x = {x}) :
    ∃ Q' : Setoid J,
      Q' ≤ Q ∧ IsBorelPartition Q' ∧ HasRerandomizingProperty Q' π ∧
      R ≤ Q' ∧ (finiteClassUnion Q') = finiteClassUnion Q ∧
      (∀ x : J, (equivClass (P ⊔ Q') x).Infinite ∨ equivClass (P ⊔ Q') x = {x}) ∧
      (∀ x : J, equivClass P x = {x} → (equivClass Q' x).Infinite ∨ equivClass Q' x = {x}) ∧
      psi π R + psi π (P ⊔ Q') - psi π P - psi π Q' =
        psi π R + psi π (P ⊔ Q) - psi π P - psi π Q := by
  let S : Set J := {x : J | (equivClass P x).encard = 1}
  have hS_meas : MeasurableSet S := hP.measurableSet_equivClass_encard_eq 1
  have hS_iff : ∀ x : J, x ∈ S ↔ equivClass P x = {x} := fun x ↦ by
    simp only [S, Set.mem_ofPred_eq, Set.encard_eq_one]
    exact ⟨fun ⟨y, hy⟩ ↦ (Set.mem_singleton_iff.mp (hy ▸ self_mem_equivClass P x)) ▸ hy,
      fun hx ↦ ⟨x, hx⟩⟩
  let Q' : Setoid J := splitFiniteBy Q Sᶜ
  have hQ'_le : Q' ≤ Q := splitFiniteBy_le Q Sᶜ
  have hQ'_borel : IsBorelPartition Q' := isBorelPartition_splitFiniteBy hQ hS_meas.compl
  have hrrQ' : HasRerandomizingProperty Q' π :=
    hasRerandomizingProperty_of_split_finite hQ hQ'_borel hQ'_le
      (fun x hx ↦ equivClass_splitFiniteBy_of_infinite Q Sᶜ hx) hrrQ
  have hRQ' : R ≤ Q' := fun x y hRxy ↦ by
    by_cases hxQ : x ∈ finiteClassUnion Q
    · have hxy := eq_of_rel_of_singleton_equivClass (hR_sing x (Or.inr hxQ)) hRxy
      subst hxy; exact Q'.refl' y
    · exact ⟨hRQ hRxy, Or.inl hxQ⟩
  have hQ'_sing_of_S : ∀ x : J, (equivClass Q x).Finite → x ∈ S → equivClass (P ⊔ Q') x = {x} :=
    fun x hx hxS ↦ equivClass_sup_singleton_of_singletons ((hS_iff x).mp hxS)
      (equivClass_splitFiniteBy_of_finite_notMem Q Sᶜ hx (by simpa using hxS))
  have hsup'_inf_of_notS : ∀ {x : J}, (equivClass (P ⊔ Q) x).Infinite → x ∉ S →
      (equivClass (P ⊔ Q') x).Infinite := by
    intro x hinf hxS hfin'
    have hsub_compl : equivClass (P ⊔ Q) x \ S ⊆ equivClass (P ⊔ Q') x := fun z ⟨hz, hzS⟩ ↦
      sup_splitFiniteBy_compl_singletons hS_iff hz hxS hzS
    have hQ_all_fin : ∀ u ∈ equivClass (P ⊔ Q) x \ S, (equivClass Q u).Finite := by
      intro u ⟨hu, huS⟩; by_contra huQ_inf
      have hQ'u_sub : equivClass Q' u ⊆ equivClass (P ⊔ Q') x := fun v huv ↦
        (P ⊔ Q').trans' (hsub_compl ⟨hu, huS⟩) ((le_sup_right : Q' ≤ P ⊔ Q') huv)
      exact huQ_inf ((equivClass_splitFiniteBy_of_infinite Q Sᶜ huQ_inf) ▸ hfin'.subset hQ'u_sub)
    have hcover : equivClass (P ⊔ Q) x ⊆ ⋃ u ∈ equivClass (P ⊔ Q) x \ S, equivClass Q u := by
      intro z hz
      by_cases hzS : z ∈ S
      · by_contra hnot
        have hQz_sub_S : equivClass Q z ⊆ S := fun w hzw ↦ by
          by_contra hwS
          exact hnot (Set.mem_biUnion ⟨(P ⊔ Q).trans' hz ((le_sup_right : Q ≤ P ⊔ Q) hzw), hwS⟩
            (Q.symm' hzw))
        have hQz_eq := sup_equivClass_eq_of_subset_P_singletons hS_iff hQz_sub_S
        exact hxS (hQz_sub_S (hQz_eq ▸ (P ⊔ Q).symm' hz))
      · exact Set.mem_biUnion ⟨hz, hzS⟩ (self_mem_equivClass Q z)
    exact hinf (((hfin'.subset hsub_compl).biUnion hQ_all_fin).subset hcover)
  have hsup'_dich : ∀ x : J, (equivClass (P ⊔ Q') x).Infinite ∨ equivClass (P ⊔ Q') x = {x} := by
    intro x
    rcases hsup_dich x with hinf | hsing
    · by_cases hxS : x ∈ S
      · by_cases hxQ : (equivClass Q x).Finite
        · exact Or.inr (hQ'_sing_of_S x hxQ hxS)
        · exact Or.inl fun hfin ↦ hxQ ((equivClass_splitFiniteBy_of_infinite Q Sᶜ hxQ) ▸
            hfin.subset (equivClass_mono le_sup_right x))
      · exact Or.inl (hsup'_inf_of_notS hinf hxS)
    · exact Or.inr (Set.Subset.antisymm
        ((equivClass_mono (sup_le le_sup_left (hQ'_le.trans le_sup_right)) x).trans_eq hsing)
        (Set.singleton_subset_iff.mpr (self_mem_equivClass (P ⊔ Q') x)))
  have hsup_b : IsBorelPartition (P ⊔ Q) := isBorelPartition_sup hP hQ
  have hsup'_b : IsBorelPartition (P ⊔ Q') := isBorelPartition_sup hP hQ'_borel
  let g : J → ℝ := fun x ↦
    (invClassCard (P ⊔ Q') x - invClassCard Q' x) - (invClassCard (P ⊔ Q) x - invClassCard Q x)
  have hg_int : Integrable g π :=
    (hsup'_b.integrable_invClassCard.sub hQ'_borel.integrable_invClassCard).sub
      (hsup_b.integrable_invClassCard.sub hQ.integrable_invClassCard)
  have hg_zero : ∫ x, g x ∂π = 0 := by
    refine integral_eq_zero_of_hasRerandomizingProperty hQ hrrQ hg_int (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · have hQ'inf : (equivClass Q' x).Infinite :=
        (equivClass_splitFiniteBy_of_infinite Q Sᶜ hx) ▸ hx
      simp [g, invClassCard_of_infinite hx, invClassCard_of_infinite hQ'inf,
        invClassCard_of_infinite (P := P ⊔ Q)
          (fun hfin ↦ hx (hfin.subset (equivClass_mono le_sup_right x))),
        invClassCard_of_infinite (P := P ⊔ Q')
          (fun hfin ↦ hQ'inf (hfin.subset (equivClass_mono le_sup_right x)))]
    · by_cases hsingQ : equivClass Q x = {x}
      · rw [show hx.toFinset = {x} by ext y; simp [hsingQ], Finset.sum_singleton]
        have hQ'inv : invClassCard Q' x = invClassCard Q x := by
          rw [invClassCard_eq_one_iff.mpr (Set.Subset.antisymm
              ((equivClass_mono hQ'_le x).trans_eq hsingQ)
              (Set.singleton_subset_iff.mpr (self_mem_equivClass Q' x))),
            invClassCard_eq_one_iff.mpr hsingQ]
        have hSinv : invClassCard (P ⊔ Q') x = invClassCard (P ⊔ Q) x := by
          rcases hsup_dich x with hinf | hsing
          · exact if hxS : x ∈ S then
              (hinf ((equivClass_sup_singleton_of_singletons ((hS_iff x).mp hxS) hsingQ) ▸
                Set.finite_singleton x)).elim
            else by rw [invClassCard_of_infinite (hsup'_inf_of_notS hinf hxS),
              invClassCard_of_infinite hinf]
          · have hsub_s :=
              (equivClass_mono (sup_le le_sup_left (hQ'_le.trans le_sup_right)) x).trans_eq hsing
            rw [invClassCard_eq_one_iff.mpr (Set.Subset.antisymm hsub_s
                (Set.singleton_subset_iff.mpr (self_mem_equivClass (P ⊔ Q') x))),
              invClassCard_eq_one_iff.mpr hsing]
        simp [g, hQ'inv, hSinv]
      · have hsup_inf : (equivClass (P ⊔ Q) x).Infinite := (hsup_dich x).elim id fun hsing ↦
          (hsingQ (Set.Subset.antisymm ((equivClass_mono le_sup_right x).trans_eq hsing)
            (Set.singleton_subset_iff.mpr (self_mem_equivClass Q x)))).elim
        have hne_diff : (equivClass Q x ∩ Sᶜ).Nonempty := by
          by_contra hempty
          exact hsup_inf ((sup_equivClass_eq_of_subset_P_singletons hS_iff
            fun y hy ↦ by by_contra hyS; exact hempty ⟨y, hy, hyS⟩) ▸ hx)
        simp only [g, Finset.sum_sub_distrib]
        have hsumQ' : ∑ y ∈ hx.toFinset, invClassCard Q' y =
            ((equivClass Q x ∩ S).ncard : ℝ) + 1 := by
          rw [sum_invClassCard_splitFiniteBy_of_nonempty hx hne_diff,
            show equivClass Q x \ Sᶜ = equivClass Q x ∩ S by ext y; simp]
        have hsumSup : ∑ y ∈ hx.toFinset, invClassCard (P ⊔ Q) y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ invClassCard_of_infinite
            ((equivClass_eq_iff.mpr ((le_sup_right : Q ≤ P ⊔ Q) (Q.symm' (hx.mem_toFinset.mp hy))))
              ▸ hsup_inf)
        have hsumSup' : ∑ y ∈ hx.toFinset, invClassCard (P ⊔ Q') y =
            ((equivClass Q x ∩ S).ncard : ℝ) := by
          classical
          have hS_fin : (equivClass Q x ∩ S).Finite := hx.subset Set.inter_subset_left
          have hcongr : ∀ y ∈ hx.toFinset, invClassCard (P ⊔ Q') y = if y ∈ S then 1 else 0 := by
            intro y hy
            have hxy : Q x y := hx.mem_toFinset.mp hy
            by_cases hyS : y ∈ S
            · simp only [hyS, ↓reduceIte]
              exact invClassCard_eq_one_iff.mpr
                (hQ'_sing_of_S y ((equivClass_eq_iff.mpr hxy) ▸ hx) hyS)
            · simp only [hyS, ↓reduceIte]
              exact invClassCard_of_infinite (hsup'_inf_of_notS
                ((equivClass_eq_iff.mpr ((le_sup_right : Q ≤ P ⊔ Q) hxy)) ▸ hsup_inf) hyS)
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_one, Set.ncard_eq_toFinset_card _ hS_fin]
          congr 2; ext y; simp [Set.mem_inter_iff]
        rw [hsumSup', hsumQ', hsumSup, sum_invClassCard_equivClass hx]; ring
  have hpsi_eq : (psi π (P ⊔ Q') - psi π Q') - (psi π (P ⊔ Q) - psi π Q) = 0 :=
    (integral_diff_diff_eq hsup'_b hQ'_borel hsup_b hQ).symm.trans hg_zero
  refine ⟨Q', hQ'_le, hQ'_borel, hrrQ', hRQ', finiteClassUnion_splitFiniteBy Q Sᶜ, hsup'_dich,
    fun x hPx ↦ ?_, by linarith⟩
  by_cases hxQ : (equivClass Q x).Finite
  · exact Or.inr (equivClass_splitFiniteBy_of_finite_notMem Q Sᶜ hxQ
      (by simpa using (hS_iff x).mpr hPx))
  · exact Or.inl (by rw [equivClass_splitFiniteBy_of_infinite Q Sᶜ hxQ]; exact hxQ)

private structure Step3State (π : Measure J) (R : Setoid J) (C : ℝ) where
  (P Q : Setoid J)
  (hP : IsBorelPartition P) (hQ : IsBorelPartition Q)
  (hrrP : HasRerandomizingProperty P π) (hrrQ : HasRerandomizingProperty Q π)
  (hRP : R ≤ P) (hRQ : R ≤ Q)
  (hR_sing : ∀ x ∈ finiteClassUnion P ∪ finiteClassUnion Q, equivClass R x = {x})
  (hsup_dich : ∀ x : J, (equivClass (P ⊔ Q) x).Infinite ∨ equivClass (P ⊔ Q) x = {x})
  (hdiff : psi π R + psi π (P ⊔ Q) - psi π P - psi π Q = C)

private lemma step3State_next [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {R : Setoid J} {C : ℝ} (s : Step3State π R C) :
    ∃ s' : Step3State π R C,
      s'.P ≤ s.P ∧ s'.Q ≤ s.Q ∧
      finiteClassUnion s'.P = finiteClassUnion s.P ∧
      finiteClassUnion s'.Q = finiteClassUnion s.Q ∧
      (∀ x : J, equivClass s.P x = {x} →
        (equivClass s'.Q x).Infinite ∨ equivClass s'.Q x = {x}) ∧
      (∀ x : J, equivClass s'.Q x = {x} →
        (equivClass s'.P x).Infinite ∨ equivClass s'.P x = {x}) := by
  obtain ⟨Q', hQ'_le, hQ'_b, hrrQ', hRQ', hQ'fin, hsup1_dich, hQ'_of_Psing, hdiff1⟩ :=
    psi_supermod_step3_right s.hP s.hQ s.hrrQ s.hRQ s.hR_sing s.hsup_dich
  have hR_sing1 : ∀ x ∈ finiteClassUnion Q' ∪ finiteClassUnion s.P, equivClass R x = {x} :=
    fun x hx ↦ s.hR_sing x (hx.elim (fun h ↦ Or.inr (hQ'fin ▸ h)) Or.inl)
  have hsup1_comm : ∀ x : J, (equivClass (Q' ⊔ s.P) x).Infinite ∨ equivClass (Q' ⊔ s.P) x = {x} :=
    fun x ↦ by simpa [sup_comm] using hsup1_dich x
  obtain ⟨P', hP'_le, hP'_b, hrrP', hRP', hP'fin, hsup2_dich, hP'_of_Q'sing, hdiff2⟩ :=
    psi_supermod_step3_right hQ'_b s.hP s.hrrP s.hRP hR_sing1 hsup1_comm
  have hR_sing2 : ∀ x ∈ finiteClassUnion P' ∪ finiteClassUnion Q', equivClass R x = {x} :=
    fun x hx ↦ hR_sing1 x (hx.elim (fun h ↦ Or.inr (hP'fin ▸ h)) Or.inl)
  have hsup2_comm : ∀ x : J, (equivClass (P' ⊔ Q') x).Infinite ∨ equivClass (P' ⊔ Q') x = {x} :=
    fun x ↦ by simpa [sup_comm] using hsup2_dich x
  have hdiff_eq : psi π R + psi π (P' ⊔ Q') - psi π P' - psi π Q' = C := by
    rw [sup_comm]
    linarith [hdiff1, hdiff2, s.hdiff, show psi π (Q' ⊔ s.P) = psi π (s.P ⊔ Q') by rw [sup_comm]]
  exact ⟨⟨P', Q', hP'_b, hQ'_b, hrrP', hrrQ', hRP', hRQ', hR_sing2, hsup2_comm, hdiff_eq⟩,
    hP'_le, hQ'_le, hP'fin, hQ'fin, hQ'_of_Psing, hP'_of_Q'sing⟩

private lemma step3_limit_nonneg {π : Measure J} {R : Setoid J} {C : ℝ}
    {stepFn : Step3State π R C → Step3State π R C} {seq : ℕ → Step3State π R C}
    (hseq_succ : ∀ n, seq (n + 1) = stepFn (seq n))
    (hstepP : ∀ s, (stepFn s).P ≤ s.P) (hstepQ : ∀ s, (stepFn s).Q ≤ s.Q)
    (hseq_Pfin : ∀ n, finiteClassUnion (seq n).P = finiteClassUnion (seq 0).P)
    (hseq_Qfin : ∀ n, finiteClassUnion (seq n).Q = finiteClassUnion (seq 0).Q)
    (hstepQ_of_P : ∀ (s : Step3State π R C) (x : J),
      equivClass s.P x = {x} →
        (equivClass (stepFn s).Q x).Infinite ∨ equivClass (stepFn s).Q x = {x})
    (hstepP_of_Q : ∀ (s : Step3State π R C) (x : J),
      equivClass (stepFn s).Q x = {x} →
        (equivClass (stepFn s).P x).Infinite ∨ equivClass (stepFn s).P x = {x})
    (x : J) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n ↦
      invClassCard R x + invClassCard ((seq n).P ⊔ (seq n).Q) x -
        invClassCard (seq n).P x - invClassCard (seq n).Q x) atTop (𝓝 L) := by
  obtain ⟨nP, hnP⟩ := exists_stabilize_antitone_equivClass (fun n ↦ (seq n).P)
    (fun n ↦ by rw [hseq_succ]; exact hstepP (seq n)) hseq_Pfin x
  obtain ⟨nQ, hnQ⟩ := exists_stabilize_antitone_equivClass (fun n ↦ (seq n).Q)
    (fun n ↦ by rw [hseq_succ]; exact hstepQ (seq n)) hseq_Qfin x
  have hsup_mono : ∀ {m n : ℕ}, m ≤ n →
      invClassCard ((seq m).P ⊔ (seq m).Q) x ≤ invClassCard ((seq n).P ⊔ (seq n).Q) x := by
    intro m n hmn; induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans (invClassCard_anti ?_ x); rw [hseq_succ]
      exact sup_le ((hstepP (seq k)).trans le_sup_left) ((hstepQ (seq k)).trans le_sup_right)
  have hex_nS : ∃ nS : ℕ, ∀ n ≥ nS,
      invClassCard ((seq n).P ⊔ (seq n).Q) x = invClassCard ((seq nS).P ⊔ (seq nS).Q) x := by
    if h1 : ∃ n, invClassCard ((seq n).P ⊔ (seq n).Q) x = 1 then
      obtain ⟨nS, hnS⟩ := h1
      exact ⟨nS, fun n hn ↦ le_antisymm (by rw [hnS]; exact invClassCard_le_one _ x) (hsup_mono hn)⟩
    else
      have hz : ∀ k, invClassCard ((seq k).P ⊔ (seq k).Q) x = 0 := fun k ↦
        ((seq k).hsup_dich x).elim invClassCard_of_infinite fun h ↦
          (h1 ⟨k, invClassCard_eq_one_iff.mpr h⟩).elim
      exact ⟨0, fun n _ ↦ by rw [hz n, hz 0]⟩
  obtain ⟨nS, hnS⟩ := hex_nS
  let N : ℕ := max (max nP nQ) nS
  have hNP : nP ≤ N := (le_max_left nP nQ).trans (le_max_left _ nS)
  have hNQ : nQ ≤ N := (le_max_right nP nQ).trans (le_max_left _ nS)
  have hNS : nS ≤ N := le_max_right _ nS
  let fn (n : ℕ) : ℝ := invClassCard R x + invClassCard ((seq n).P ⊔ (seq n).Q) x -
    invClassCard (seq n).P x - invClassCard (seq n).Q x
  have hconst : ∀ n ≥ N, fn n = fn N := fun n hn ↦ by
    have hPe := invClassCard_eq_of_stabilized (fun k ↦ (seq k).P) (hnP n (hNP.trans hn)) (hnP N hNP)
    have hQe := invClassCard_eq_of_stabilized (fun k ↦ (seq k).Q) (hnQ n (hNQ.trans hn)) (hnQ N hNQ)
    have hSe : invClassCard ((seq n).P ⊔ (seq n).Q) x = invClassCard ((seq N).P ⊔ (seq N).Q) x := by
      rw [hnS n (hNS.trans hn), hnS N hNS]
    simp only [fn, hPe, hQe, hSe]
  have htr : ∀ {T : ℕ → Setoid J} {nT : ℕ} (hNT : nT ≤ N)
      (hnT : ∀ n ≥ nT, ((equivClass (T n) x).Infinite ∧ (equivClass (T nT) x).Infinite) ∨
        equivClass (T n) x = equivClass (T nT) x),
      ((equivClass (T (N + 1)) x).Infinite ∨ equivClass (T (N + 1)) x = {x}) →
        (equivClass (T N) x).Infinite ∨ equivClass (T N) x = {x} := by
    intro T nT hNT hnT hnext
    rcases hnT (N + 1) (hNT.trans (Nat.le_succ N)) with ⟨_, hinf0⟩ | heq1 <;>
      rcases hnT N hNT with ⟨hinfN, _⟩ | heq2
    · exact Or.inl hinfN
    · exact Or.inl (heq2.symm ▸ hinf0)
    · exact Or.inl hinfN
    · rwa [heq1.trans heq2.symm] at hnext
  have hfnN_nonneg : 0 ≤ fn N := by
    dsimp only [fn]
    by_cases hPsing : equivClass (seq N).P x = {x}
    · have hxPfin : x ∈ finiteClassUnion (seq N).P := by
        rw [mem_finiteClassUnion_iff, hPsing]; exact Set.finite_singleton x
      have hR1 := invClassCard_eq_one_iff.mpr ((seq N).hR_sing x (Or.inl hxPfin))
      have hP1 := invClassCard_eq_one_iff.mpr hPsing
      rcases htr hNQ hnQ (by rw [hseq_succ]; exact hstepQ_of_P (seq N) x hPsing) with hQinf | hQsing
      · have hQ0 := invClassCard_of_infinite hQinf
        have hS0 := invClassCard_of_infinite (P := (seq N).P ⊔ (seq N).Q)
          (fun hfin ↦ hQinf (hfin.subset (equivClass_mono le_sup_right x)))
        linarith
      · have hQ1 := invClassCard_eq_one_iff.mpr hQsing
        have hS1 :=
          invClassCard_eq_one_iff.mpr (equivClass_sup_singleton_of_singletons hPsing hQsing)
        linarith
    · by_cases hQsing : equivClass (seq N).Q x = {x}
      · have hxQfin : x ∈ finiteClassUnion (seq N).Q := by
          rw [mem_finiteClassUnion_iff, hQsing]; exact Set.finite_singleton x
        have hR1 := invClassCard_eq_one_iff.mpr ((seq N).hR_sing x (Or.inr hxQfin))
        have hQ1 := invClassCard_eq_one_iff.mpr hQsing
        have hQsing' : equivClass (stepFn (seq N)).Q x = {x} := Set.Subset.antisymm
          ((equivClass_mono (hstepQ (seq N)) x).trans_eq hQsing)
          (Set.singleton_subset_iff.mpr (self_mem_equivClass (stepFn (seq N)).Q x))
        rcases htr hNP hnP (by rw [hseq_succ]; exact hstepP_of_Q (seq N) x hQsing') with hPinf | hPs
        · have hP0 := invClassCard_of_infinite hPinf
          have hS0 := invClassCard_of_infinite (P := (seq N).P ⊔ (seq N).Q)
            (fun hfin ↦ hPinf (hfin.subset (equivClass_mono le_sup_left x)))
          linarith
        · exact (hPsing hPs).elim
      · by_cases hxfin : x ∈ finiteClassUnion (seq N).P ∪ finiteClassUnion (seq N).Q
        · linarith [invClassCard_eq_one_iff.mpr ((seq N).hR_sing x hxfin),
            invClassCard_le_half_of_ne_singleton hPsing,
            invClassCard_le_half_of_ne_singleton hQsing,
            invClassCard_nonneg ((seq N).P ⊔ (seq N).Q) x]
        · have hPinf : (equivClass (seq N).P x).Infinite := fun h ↦ hxfin (Or.inl h)
          linarith [invClassCard_of_infinite hPinf,
            invClassCard_of_infinite (show (equivClass (seq N).Q x).Infinite from
              fun h ↦ hxfin (Or.inr h)),
            invClassCard_of_infinite (P := (seq N).P ⊔ (seq N).Q)
              (fun hfin ↦ hPinf (hfin.subset (equivClass_mono le_sup_left x))),
            invClassCard_nonneg R x]
  exact ⟨fn N, hfnN_nonneg, tendsto_atTop_of_eventually_const (i₀ := N) hconst⟩

/-- Supermodularity of `Setoid.psi`: for Borel partitions `P`, `Q`, `R` on a standard Borel space
with a finite measure `π` such that `P` and `Q` have the re-randomizing property, `R ≤ P`, and
`R ≤ Q`, we have `psi π P + psi π Q ≤ psi π R + psi π (P ⊔ Q)`.

Note: `R` is only required to be a Borel partition; re-randomization is only used for `P`, `Q`,
and `P ⊔ Q`. -/
theorem psi_supermod [StandardBorelSpace J] {π : Measure J} [IsFiniteMeasure π]
    {P Q R : Setoid J} (hP : IsBorelPartition P) (hQ : IsBorelPartition Q)
    (hR : IsBorelPartition R) (hrrP : HasRerandomizingProperty P π)
    (hrrQ : HasRerandomizingProperty Q π) (hRP : R ≤ P) (hRQ : R ≤ Q) :
    psi π P + psi π Q ≤ psi π R + psi π (P ⊔ Q) := by
  obtain ⟨Q₁, R₁, hQ₁, hR₁, hrrQ₁, hR₁P, hR₁Q₁, _, hQ₁fin, hR₁_on_Q, _, hdiff₁⟩ :=
    psi_supermod_step1_right hQ hR hrrQ hRP hRQ
  obtain ⟨P₂, R₂, hP₂, hR₂, hrrP₂, hR₂Q₁, hR₂P₂, _, hP₂fin, hR₂_on_P, hR₂_pres, hdiff₂⟩ :=
    psi_supermod_step1_right hP hR₁ hrrP hR₁Q₁ hR₁P
  have hR₂_sing : ∀ x ∈ finiteClassUnion P₂ ∪ finiteClassUnion Q₁, equivClass R₂ x = {x} :=
    fun x hx ↦ hx.elim (fun h ↦ hR₂_on_P x (hP₂fin ▸ h))
      (fun h ↦ hR₂_pres x (hR₁_on_Q x (hQ₁fin ▸ h)))
  obtain ⟨P₃, Q₃, hP₃, hQ₃, hrrP₃, hrrQ₃, hR₂P₃, hR₂Q₃, hR₂_sing₃, hsup₃_dich, hdiff₃⟩ :=
    psi_supermod_step2 hP₂ hQ₁ hR₂ hrrP₂ hrrQ₁ hR₂P₂ hR₂Q₁ hR₂_sing
  let C : ℝ := psi π R₂ + psi π (P₃ ⊔ Q₃) - psi π P₃ - psi π Q₃
  let s₀ : Step3State π R₂ C := ⟨P₃, Q₃, hP₃, hQ₃, hrrP₃, hrrQ₃, hR₂P₃, hR₂Q₃, hR₂_sing₃,
    hsup₃_dich, rfl⟩
  choose stepFn hstepP hstepQ hstepPfin hstepQfin hstepQ_of_P hstepP_of_Q using
    fun s : Step3State π R₂ C ↦ step3State_next s
  let seq : ℕ → Step3State π R₂ C := fun n ↦ stepFn^[n] s₀
  have hseq_succ : ∀ n, seq (n + 1) = stepFn (seq n) := fun n ↦ Function.iterate_succ_apply' _ n s₀
  have hseq_Pfin : ∀ n, finiteClassUnion (seq n).P = finiteClassUnion (seq 0).P := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [hseq_succ, hstepPfin, ih]
  have hseq_Qfin : ∀ n, finiteClassUnion (seq n).Q = finiteClassUnion (seq 0).Q := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [hseq_succ, hstepQfin, ih]
  let fn : ℕ → J → ℝ := fun n x ↦
    invClassCard R₂ x + invClassCard ((seq n).P ⊔ (seq n).Q) x -
      invClassCard (seq n).P x - invClassCard (seq n).Q x
  have hfn_int : ∀ n, ∫ x, fn n x ∂π = C := fun n ↦
    (integral_supermod_eq (seq n).hP (seq n).hQ hR₂
      (isBorelPartition_sup (seq n).hP (seq n).hQ)).trans (seq n).hdiff
  have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) π := fun n ↦
    ((((hR₂.measurable_invClassCard.add
      (isBorelPartition_sup (seq n).hP (seq n).hQ).measurable_invClassCard).sub
      (seq n).hP.measurable_invClassCard).sub
      (seq n).hQ.measurable_invClassCard)).aestronglyMeasurable
  have hfn_bound : ∀ n x, ‖fn n x‖ ≤ (4 : ℝ) := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_le]; simp only [fn]
    constructor <;> linarith [invClassCard_nonneg R₂ x, invClassCard_le_one R₂ x,
      invClassCard_nonneg ((seq n).P ⊔ (seq n).Q) x, invClassCard_le_one ((seq n).P ⊔ (seq n).Q) x,
      invClassCard_nonneg (seq n).P x, invClassCard_le_one (seq n).P x,
      invClassCard_nonneg (seq n).Q x, invClassCard_le_one (seq n).Q x]
  choose fLim hfLim_nonneg hfLim_tendsto using fun x ↦
    step3_limit_nonneg hseq_succ hstepP hstepQ hseq_Pfin hseq_Qfin hstepQ_of_P hstepP_of_Q x
  have hlim_int : Tendsto (fun n ↦ ∫ x, fn n x ∂π) atTop (𝓝 (∫ x, fLim x ∂π)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ)) hfn_meas (integrable_const 4)
      (fun n ↦ ae_of_all _ (hfn_bound n)) (ae_of_all _ hfLim_tendsto)
  have hconst_int : Tendsto (fun n ↦ ∫ x, fn n x ∂π) atTop (𝓝 C) :=
    (funext hfn_int) ▸ tendsto_const_nhds
  have hC_nonneg : 0 ≤ C := (tendsto_nhds_unique hconst_int hlim_int) ▸ integral_nonneg hfLim_nonneg
  have hsup_comm : psi π (Q₁ ⊔ P₂) = psi π (P₂ ⊔ Q₁) := by rw [sup_comm]
  have hsup_comm2 : psi π (Q₁ ⊔ P) = psi π (P ⊔ Q₁) := by rw [sup_comm]
  linarith [hdiff₁, hdiff₂, hdiff₃, hC_nonneg, hsup_comm, hsup_comm2]

end PsiSupermod

end Papers.arxiv_2311_03868
