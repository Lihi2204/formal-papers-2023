module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import Papers.arxiv_2311_00446.GoodInitialData
public import Papers.arxiv_2311_00446.TangentCurves

/-!
# Measurability and Full Liouville Measure of Good Initial Data (`arXiv:2311.00446v1`)

Establishes Borel measurability and Lebesgue nullity of the bad initial data set
$\mathcal{B} = T\mathcal{Q} \setminus \mathcal{G}$ (Section 2.3), together with the shifted
and permuted full-measure good initial data subsets $\mathcal{G}_r \subset T\mathcal{Q}_r$ and
$\mathcal{G}_{\mathcal{P}_r} \subset T\mathcal{P}_r$, for Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `measurableSet_nonBinaryOrbit`, `measurableSet_goodInitialData`,
  `measurableSet_badInitialData`: Borel measurability of the non-binary $W$-orbit, $\mathcal{G}$,
  and $\mathcal{B}$.
* `volume_badInitialData_eq_zero`, `liouvilleMeasure_compl_goodInitialData`: Lebesgue nullity
  $\mathscr{L}(\mathcal{B}) = 0$ and $\Lambda(\mathcal{G}^c) = 0$.
* `orderedGoodInitialData`, `orderedLiouvilleMeasure_compl_orderedGoodInitialData`:
  shifted full-measure initial data $\mathcal{G}_r = (S_{2r}, \mathrm{id})(\mathcal{G})
  \subset T\mathcal{Q}_r$.
* `hardSphereTangentBundle_eq_iUnion_perm`, `hardSphereGoodInitialData`,
  `hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData`: decomposition of
  $T\mathcal{P}_r$ over $\mathfrak{s}(N)$ and full-measure initial data
  $\mathcal{G}_{\mathcal{P}_r} \subset T\mathcal{P}_r$.

## Source correspondence

* Section 2.3, remark following Definition 2.1: `volume_badInitialData_eq_zero`,
  `liouvilleMeasure_compl_goodInitialData`.
* Section 1.1 and Section 3 (Corollary): `orderedGoodInitialData`,
  `orderedLiouvilleMeasure_compl_orderedGoodInitialData`,
  `hardSphereGoodInitialData`, `hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData`.

## Formalization Notes

* Uses the repaired shift scaling $S_{2r}$ and bundle order $(\pi \circ S_{2r}, \pi)$ matching
  `TableGeometry` and `TangentBundle`. See `Papers/arxiv_2311_00446/Errata.lean`.
-/

namespace Papers.arxiv_2311_00446

open MeasureTheory

public section

private theorem exists_col_time_iff (a₁ b₁ a₂ b₂ : ℝ) :
    (∃ s : ℝ, a₁ + s * b₁ = 0 ∧ a₂ + s * b₂ = 0) ↔
      a₁ * b₂ = a₂ * b₁ ∧ (b₁ = 0 ∧ b₂ = 0 → a₁ = 0 ∧ a₂ = 0) := by
  constructor
  · rintro ⟨s, hs1, hs2⟩
    refine ⟨?_, ?_⟩
    · have h1 : a₁ = -(s * b₁) := by linarith
      have h2 : a₂ = -(s * b₂) := by linarith
      rw [h1, h2]
      ring
    · rintro ⟨rfl, rfl⟩
      constructor <;> linarith
  · rintro ⟨hdet, hzero⟩
    by_cases hb1 : b₁ = 0
    · by_cases hb2 : b₂ = 0
      · obtain ⟨ha1, ha2⟩ := hzero ⟨hb1, hb2⟩
        exact ⟨0, by simp [ha1], by simp [ha2]⟩
      · refine ⟨-a₂ / b₂, ?_, ?_⟩
        · have : a₁ * b₂ = 0 := by rw [hdet, hb1, mul_zero]
          rcases mul_eq_zero.mp this with ha1 | hb2'
          · simp [ha1, hb1]
          · exact absurd hb2' hb2
        · field_simp [hb2]
          ring
    · refine ⟨-a₁ / b₁, ?_, ?_⟩
      · field_simp [hb1]
        ring
      · have hnum : a₂ * b₁ - a₁ * b₂ = 0 := by linarith
        field_simp [hb1]
        linarith

/-- The non-binary $W$-orbit is Borel measurable in $\mathbb{R}^N$. -/
theorem measurableSet_nonBinaryOrbit (N : ℕ) : MeasurableSet (nonBinaryOrbit N) := by
  have heq : nonBinaryOrbit N =
      ⋃ (i₁ : Fin N) (j₁ : Fin N) (_ : i₁ < j₁)
        (i₂ : Fin N) (j₂ : Fin N) (_ : i₂ < j₂) (_ : (i₁, j₁) ≠ (i₂, j₂)),
          {Y : ConfigSpace N | Y i₁ = Y j₁} ∩ {Y : ConfigSpace N | Y i₂ = Y j₂} := by
    ext Y
    simp only [mem_nonBinaryOrbit_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, h1, h2⟩
      exact ⟨i₁, j₁, hij1, i₂, j₂, hij2, hne, h1, h2⟩
    · rintro ⟨i₁, j₁, hij1, i₂, j₂, hij2, hne, h1, h2⟩
      exact ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, h1, h2⟩
  rw [heq]
  refine MeasurableSet.iUnion fun i₁ => MeasurableSet.iUnion fun j₁ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i₂ =>
    MeasurableSet.iUnion fun j₂ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => ?_
  exact (isClosed_eq (continuous_coord N i₁) (continuous_coord N j₁)).measurableSet.inter
    (isClosed_eq (continuous_coord N i₂) (continuous_coord N j₂)).measurableSet

/-- The good initial data set $\mathcal{G}$ is Borel measurable in $\mathbb{R}^{2N}$. -/
theorem measurableSet_goodInitialData (N : ℕ) : MeasurableSet (goodInitialData N) := by
  let S_np : Set (ConfigSpace N × ConfigSpace N) :=
    ⋃ (i : Fin N) (j : Fin N) (_ : i < j),
      {Z : ConfigSpace N × ConfigSpace N | Z.1 i = Z.1 j ∧ Z.2 i = Z.2 j}
  let S_sim : Set (ConfigSpace N × ConfigSpace N) :=
    ⋃ (i₁ : Fin N) (j₁ : Fin N) (_ : i₁ < j₁)
      (i₂ : Fin N) (j₂ : Fin N) (_ : i₂ < j₂) (_ : (i₁, j₁) ≠ (i₂, j₂)),
      {Z : ConfigSpace N × ConfigSpace N |
        (Z.1 i₁ - Z.1 j₁) * (Z.2 i₂ - Z.2 j₂) = (Z.1 i₂ - Z.1 j₂) * (Z.2 i₁ - Z.2 j₁) ∧
          (Z.2 i₁ - Z.2 j₁ = 0 ∧ Z.2 i₂ - Z.2 j₂ = 0 →
            Z.1 i₁ - Z.1 j₁ = 0 ∧ Z.1 i₂ - Z.1 j₂ = 0)}
  have heq : goodInitialData N = tableTangentBundle N \ (S_np ∪ S_sim) := by
    ext Z
    simp only [mem_goodInitialData_iff_atMostOnePair, Set.mem_sdiff, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, S_np, S_sim]
    constructor
    · rintro ⟨hT, hnp, hline⟩
      refine ⟨hT, ?_⟩
      rintro (⟨i, j, hij, h1, h2⟩ | ⟨i₁, j₁, hij1, i₂, j₂, hij2, hne, hcond⟩)
      · exact (hnp i j hij).elim (· h1) (· h2)
      · obtain ⟨s, hs1, hs2⟩ := (exists_col_time_iff
          (Z.1 i₁ - Z.1 j₁) (Z.2 i₁ - Z.2 j₁) (Z.1 i₂ - Z.1 j₂) (Z.2 i₂ - Z.2 j₂)).mpr hcond
        apply hline s i₁ j₁ i₂ j₂ hij1 hij2 hne
        constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith
    · rintro ⟨hT, hnot⟩
      refine ⟨hT, fun i j hij => ?_, fun s i₁ j₁ i₂ j₂ hij1 hij2 hne ⟨hs1, hs2⟩ => ?_⟩
      · by_contra hboth
        push Not at hboth
        exact hnot (Or.inl ⟨i, j, hij, hboth⟩)
      · apply hnot
        refine Or.inr ⟨i₁, j₁, hij1, i₂, j₂, hij2, hne, ?_⟩
        refine (exists_col_time_iff
          (Z.1 i₁ - Z.1 j₁) (Z.2 i₁ - Z.2 j₁) (Z.1 i₂ - Z.1 j₂) (Z.2 i₂ - Z.2 j₂)).mp
          ⟨s, ?_, ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs1
          linarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs2
          linarith
  have hSnp : MeasurableSet S_np := by
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ?_
    exact ((isClosed_eq ((continuous_coord N i).comp continuous_fst)
      ((continuous_coord N j).comp continuous_fst)).inter
      (isClosed_eq ((continuous_coord N i).comp continuous_snd)
        ((continuous_coord N j).comp continuous_snd))).measurableSet
  have hSsim : MeasurableSet S_sim := by
    refine MeasurableSet.iUnion fun i₁ => MeasurableSet.iUnion fun j₁ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i₂ =>
      MeasurableSet.iUnion fun j₂ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => ?_
    let dx₁ : ConfigSpace N × ConfigSpace N → ℝ := fun Z => Z.1 i₁ - Z.1 j₁
    let dx₂ : ConfigSpace N × ConfigSpace N → ℝ := fun Z => Z.1 i₂ - Z.1 j₂
    let dv₁ : ConfigSpace N × ConfigSpace N → ℝ := fun Z => Z.2 i₁ - Z.2 j₁
    let dv₂ : ConfigSpace N × ConfigSpace N → ℝ := fun Z => Z.2 i₂ - Z.2 j₂
    have hcdx1 : Continuous dx₁ :=
      ((continuous_coord N i₁).comp continuous_fst).sub
        ((continuous_coord N j₁).comp continuous_fst)
    have hcdx2 : Continuous dx₂ :=
      ((continuous_coord N i₂).comp continuous_fst).sub
        ((continuous_coord N j₂).comp continuous_fst)
    have hcdv1 : Continuous dv₁ :=
      ((continuous_coord N i₁).comp continuous_snd).sub
        ((continuous_coord N j₁).comp continuous_snd)
    have hcdv2 : Continuous dv₂ :=
      ((continuous_coord N i₂).comp continuous_snd).sub
        ((continuous_coord N j₂).comp continuous_snd)
    have h1 : MeasurableSet {Z | dx₁ Z * dv₂ Z = dx₂ Z * dv₁ Z} :=
      (isClosed_eq (hcdx1.mul hcdv2) (hcdx2.mul hcdv1)).measurableSet
    have h2 : MeasurableSet
        {Z | dv₁ Z = 0 ∧ dv₂ Z = 0 → dx₁ Z = 0 ∧ dx₂ Z = 0} := by
      have himp : {Z | dv₁ Z = 0 ∧ dv₂ Z = 0 → dx₁ Z = 0 ∧ dx₂ Z = 0} =
          ({Z | dv₁ Z = 0} ∩ {Z | dv₂ Z = 0})ᶜ ∪ ({Z | dx₁ Z = 0} ∩ {Z | dx₂ Z = 0}) := by
        ext Z
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto
      rw [himp]
      exact (((isClosed_eq hcdv1 continuous_const).measurableSet.inter
        (isClosed_eq hcdv2 continuous_const).measurableSet).compl).union
        ((isClosed_eq hcdx1 continuous_const).measurableSet.inter
          (isClosed_eq hcdx2 continuous_const).measurableSet)
    exact h1.inter h2
  rw [heq]
  exact (measurableSet_tableTangentBundle N).diff (hSnp.union hSsim)

/-- The bad initial data set $\mathcal{B} = T\mathcal{Q} \setminus \mathcal{G}$ is Borel
measurable. -/
theorem measurableSet_badInitialData (N : ℕ) : MeasurableSet (badInitialData N) := by
  rw [badInitialData_def]
  exact (measurableSet_tableTangentBundle N).diff (measurableSet_goodInitialData N)

private theorem volume_prod_bilinear_null {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N}
    (hij1 : i₁ < j₁) (hij2 : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (volume.prod volume) {Z : ConfigSpace N × ConfigSpace N |
      (Z.1 i₁ - Z.1 j₁) * (Z.2 i₂ - Z.2 j₂) = (Z.1 i₂ - Z.1 j₂) * (Z.2 i₁ - Z.2 j₁)} = 0 := by
  let T : Set (ConfigSpace N × ConfigSpace N) := {Z : ConfigSpace N × ConfigSpace N |
    (Z.1 i₁ - Z.1 j₁) * (Z.2 i₂ - Z.2 j₂) = (Z.1 i₂ - Z.1 j₂) * (Z.2 i₁ - Z.2 j₁)}
  have hT_closed : IsClosed T :=
    isClosed_eq
      ((((continuous_coord N i₁).comp continuous_fst).sub
          ((continuous_coord N j₁).comp continuous_fst)).mul
        (((continuous_coord N i₂).comp continuous_snd).sub
          ((continuous_coord N j₂).comp continuous_snd)))
      ((((continuous_coord N i₂).comp continuous_fst).sub
          ((continuous_coord N j₂).comp continuous_fst)).mul
        (((continuous_coord N i₁).comp continuous_snd).sub
          ((continuous_coord N j₁).comp continuous_snd)))
  rw [Measure.prod_apply_symm hT_closed.measurableSet]
  have hnullV : (volume : Measure (ConfigSpace N)) (wallHyperplane N i₂ j₂) = 0 :=
    volume_wallHyperplane (ne_of_lt hij2)
  have hae : (fun V : ConfigSpace N => volume ((fun X : ConfigSpace N => (X, V)) ⁻¹' T))
      =ᵐ[volume] fun _ => 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hnullV] with V hV
    have hVne : V i₂ - V j₂ ≠ 0 :=
      sub_ne_zero.mpr (by simpa [mem_wallHyperplane_iff] using hV)
    let a := V i₂ - V j₂
    let b := V i₁ - V j₁
    let P : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.C a * (MvPolynomial.X i₁ - MvPolynomial.X j₁) -
        MvPolynomial.C b * (MvPolynomial.X i₂ - MvPolynomial.X j₂)
    have hP : P ≠ 0 := by
      have hex_k : ∃ k : Fin N, (k = i₁ ∨ k = j₁) ∧ k ≠ i₂ ∧ k ≠ j₂ := by
        by_cases h1 : i₁ ≠ i₂ ∧ i₁ ≠ j₂
        · exact ⟨i₁, Or.inl rfl, h1.1, h1.2⟩
        · by_cases h2 : j₁ ≠ i₂ ∧ j₁ ≠ j₂
          · exact ⟨j₁, Or.inr rfl, h2.1, h2.2⟩
          · exfalso
            apply hne
            have hi1_in : i₁ = i₂ ∨ i₁ = j₂ := by tauto
            have hj1_in : j₁ = i₂ ∨ j₁ = j₂ := by tauto
            rcases hi1_in with hi1 | hi1 <;> rcases hj1_in with hj1 | hj1
            · exact absurd (hi1.trans hj1.symm) (ne_of_lt hij1)
            · exact Prod.ext hi1 hj1
            · have hlt1 : i₁.1 < j₁.1 := hij1
              have hlt2 : i₂.1 < j₂.1 := hij2
              have h1' : i₁.1 = j₂.1 := congrArg Fin.val hi1
              have h2' : j₁.1 = i₂.1 := congrArg Fin.val hj1
              omega
            · exact absurd (hi1.trans hj1.symm) (ne_of_lt hij1)
      obtain ⟨k, hk1, hki2, hkj2⟩ := hex_k
      intro h0
      have hev : MvPolynomial.eval (fun m : Fin N => if m = k then (1 : ℝ) else 0) P = 0 := by
        simp [h0]
      simp only [P, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        hki2.symm, hkj2.symm, ↓reduceIte, sub_self, mul_zero, sub_zero] at hev
      rcases hk1 with rfl | rfl
      · have hne_ji : j₁ ≠ k := ne_of_gt hij1
        simp only [↓reduceIte, hne_ji, sub_zero, mul_one] at hev
        exact hVne hev
      · have hne_ij : i₁ ≠ k := ne_of_lt hij1
        simp only [hne_ij, ↓reduceIte, zero_sub, mul_neg, mul_one, neg_eq_zero] at hev
        exact hVne hev
    have hofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin N → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin N)
    have hpre : ((fun X : ConfigSpace N => (X, V)) ⁻¹' T) =
        (@WithLp.ofLp 2 (Fin N → ℝ)) ⁻¹' {x : Fin N → ℝ | MvPolynomial.eval x P = 0} := by
      ext X
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, P, map_sub, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, a, b]
      constructor <;> intro h <;> linarith
    rw [hpre, hofLp.measure_preimage
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet]
    exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Bad initial data $\mathcal{B} = T\mathcal{Q} \setminus \mathcal{G}$ has $2N$-dimensional
Lebesgue measure $0$. -/
theorem volume_badInitialData_eq_zero (N : ℕ) :
    (volume.prod volume) (badInitialData N) = 0 := by
  let U : Set (ConfigSpace N × ConfigSpace N) :=
    (⋃ (i : Fin N) (j : Fin N) (_ : i < j),
      {Z : ConfigSpace N × ConfigSpace N | Z.1 i = Z.1 j}) ∪
    (⋃ (i₁ : Fin N) (j₁ : Fin N) (_ : i₁ < j₁)
      (i₂ : Fin N) (j₂ : Fin N) (_ : i₂ < j₂) (_ : (i₁, j₁) ≠ (i₂, j₂)),
      {Z : ConfigSpace N × ConfigSpace N |
        (Z.1 i₁ - Z.1 j₁) * (Z.2 i₂ - Z.2 j₂) = (Z.1 i₂ - Z.1 j₂) * (Z.2 i₁ - Z.2 j₁)})
  have hsub : badInitialData N ⊆ U := by
    intro Z hZ
    rw [badInitialData_def] at hZ
    rcases hZ with ⟨hT, hnotG⟩
    rw [mem_goodInitialData_iff_atMostOnePair] at hnotG
    by_cases h1 : ∃ i j : Fin N, i < j ∧ Z.1 i = Z.1 j
    · obtain ⟨i, j, hij, heq⟩ := h1
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, heq⟩⟩⟩)
    · push Not at h1
      have hnp : ∀ i j : Fin N, i < j → Z.1 i ≠ Z.1 j ∨ Z.2 i ≠ Z.2 j :=
        fun i j hij => Or.inl (h1 i j hij)
      have hex : ∃ s : ℝ, ∃ i₁ j₁ i₂ j₂ : Fin N,
          i₁ < j₁ ∧ i₂ < j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧
            (Z.1 + s • Z.2) i₁ = (Z.1 + s • Z.2) j₁ ∧
              (Z.1 + s • Z.2) i₂ = (Z.1 + s • Z.2) j₂ := by
        by_contra hno
        push Not at hno
        exact hnotG ⟨hT, hnp, fun s i₁ j₁ i₂ j₂ hij1 hij2 hne ⟨h1', h2'⟩ =>
          hno s i₁ j₁ i₂ j₂ hij1 hij2 hne h1' h2'⟩
      obtain ⟨s, i₁, j₁, i₂, j₂, hij1, hij2, hne, hs1, hs2⟩ := hex
      refine Or.inr ?_
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨i₁, j₁, hij1, i₂, j₂, hij2, hne, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs1 hs2
      have hd1 : Z.1 i₁ - Z.1 j₁ = -(s * (Z.2 i₁ - Z.2 j₁)) := by linarith
      have hd2 : Z.1 i₂ - Z.1 j₂ = -(s * (Z.2 i₂ - Z.2 j₂)) := by linarith
      rw [hd1, hd2]
      ring
  have hnullU : (volume.prod volume) U = 0 := by
    refine measure_union_null ?_ ?_
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => ?_
      have hprod : {Z : ConfigSpace N × ConfigSpace N | Z.1 i = Z.1 j} =
          wallHyperplane N i j ×ˢ Set.univ := by
        ext ⟨X, V⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, mem_wallHyperplane_iff, Set.mem_univ, and_true]
      rw [hprod, Measure.prod_prod, volume_wallHyperplane (ne_of_lt hij), zero_mul]
    · refine measure_iUnion_null fun i₁ => measure_iUnion_null fun j₁ =>
        measure_iUnion_null fun hij1 => measure_iUnion_null fun i₂ =>
        measure_iUnion_null fun j₂ => measure_iUnion_null fun hij2 =>
        measure_iUnion_null fun hne => ?_
      exact volume_prod_bilinear_null hij1 hij2 hne
  exact measure_mono_null hsub hnullU

/-- The good initial data set $\mathcal{G}$ has full Liouville measure in $T\mathcal{Q}$. -/
theorem liouvilleMeasure_compl_goodInitialData (N : ℕ) :
    liouvilleMeasure N (goodInitialData N)ᶜ = 0 := by
  rw [liouvilleMeasure_def, Measure.restrict_apply (measurableSet_goodInitialData N).compl]
  have hsub : (goodInitialData N)ᶜ ∩ tableTangentBundle N ⊆ badInitialData N := by
    intro Z hZ
    rw [badInitialData_def]
    exact ⟨hZ.2, hZ.1⟩
  exact measure_mono_null hsub (volume_badInitialData_eq_zero N)

/-- Shifted good initial data $\mathcal{G}_r := (S_{2r}, \mathrm{id})(\mathcal{G}) \subset
T\mathcal{Q}_r$. -/
noncomputable def orderedGoodInitialData (N : ℕ) (r : ℝ) : Set (ConfigSpace N × ConfigSpace N) :=
  (fun Z : ConfigSpace N × ConfigSpace N => (shiftMap N (2 * r) Z.1, Z.2)) ''
    goodInitialData N

@[simp]
theorem mem_orderedGoodInitialData_iff {N : ℕ} {r : ℝ}
    {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ orderedGoodInitialData N r ↔
      (shiftMap N (-(2 * r)) Z.1, Z.2) ∈ goodInitialData N := by
  simp only [orderedGoodInitialData, Set.mem_image]
  constructor
  · rintro ⟨⟨X, V⟩, hG, hEq⟩
    have hX : Z.1 = shiftMap N (2 * r) X := congrArg Prod.fst hEq.symm
    have hV : Z.2 = V := congrArg Prod.snd hEq.symm
    simpa [hX, hV, shiftMap_neg_add_self] using hG
  · intro hG
    refine ⟨(shiftMap N (-(2 * r)) Z.1, Z.2), hG, ?_⟩
    ext i <;> simp

/-- $\mathcal{G}_r$ is a subset of $T\mathcal{Q}_r$. -/
theorem orderedGoodInitialData_subset_orderedTableTangentBundle (N : ℕ) (r : ℝ) :
    orderedGoodInitialData N r ⊆ orderedTableTangentBundle N r := by
  rintro ⟨X, V⟩ hZ
  have hG := mem_orderedGoodInitialData_iff.mp hZ
  have hT := goodInitialData_subset_tableTangentBundle N hG
  rw [mem_tableTangentBundle_iff] at hT
  rw [mem_orderedTableTangentBundle_iff]
  refine ⟨?_, hT.2⟩
  rw [← shiftMap_add_neg_self N (2 * r) X,
    shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r)]
  exact hT.1

/-- $\mathcal{G}_r$ is Borel measurable in $\mathbb{R}^{2N}$. -/
theorem measurableSet_orderedGoodInitialData (N : ℕ) (r : ℝ) :
    MeasurableSet (orderedGoodInitialData N r) := by
  have hpre : orderedGoodInitialData N r =
      (fun Z : ConfigSpace N × ConfigSpace N => (shiftMap N (-(2 * r)) Z.1, Z.2)) ⁻¹'
        goodInitialData N := by
    ext Z
    exact mem_orderedGoodInitialData_iff
  rw [hpre]
  exact (measurableSet_goodInitialData N).preimage
    (((continuous_shiftMap N _).comp continuous_fst).prodMk continuous_snd).measurable

/-- $\mathcal{G}_r$ has full Liouville measure in $T\mathcal{Q}_r$. -/
theorem orderedLiouvilleMeasure_compl_orderedGoodInitialData (N : ℕ) (r : ℝ) :
    orderedLiouvilleMeasure N r (orderedGoodInitialData N r)ᶜ = 0 := by
  rw [orderedLiouvilleMeasure_def,
    Measure.restrict_apply (measurableSet_orderedGoodInitialData N r).compl]
  let f : ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun Z => (shiftMap N (-(2 * r)) Z.1, Z.2)
  have hf : MeasurePreserving f (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_shiftMap N (-(2 * r))).prod (MeasurePreserving.id volume)
  have hsub : (orderedGoodInitialData N r)ᶜ ∩ orderedTableTangentBundle N r ⊆
      f ⁻¹' badInitialData N := by
    rintro ⟨X, V⟩ ⟨hnotG, hT⟩
    rw [mem_orderedTableTangentBundle_iff] at hT
    have hTQ : f (X, V) ∈ tableTangentBundle N := by
      rw [mem_tableTangentBundle_iff]
      refine ⟨?_, hT.2⟩
      rw [← shiftMap_add_neg_self N (2 * r) X,
        shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r)] at hT
      exact hT.1
    have hnot : f (X, V) ∉ goodInitialData N := fun hG =>
      hnotG (mem_orderedGoodInitialData_iff.mpr hG)
    rw [Set.mem_preimage, badInitialData_def]
    exact ⟨hTQ, hnot⟩
  have hzero : (volume.prod volume) (f ⁻¹' badInitialData N) = 0 := by
    rw [hf.measure_preimage (measurableSet_badInitialData N).nullMeasurableSet]
    exact volume_badInitialData_eq_zero N
  exact measure_mono_null hsub hzero

/-- Decomposition of the full hard sphere tangent bundle $T\mathcal{P}_r$ over $\mathfrak{s}(N)$
for $r > 0$. -/
theorem hardSphereTangentBundle_eq_iUnion_perm {N : ℕ} {r : ℝ} (hr : 0 < r) :
    hardSphereTangentBundle N r =
      ⋃ π : Equiv.Perm (Fin N),
        (fun Z : ConfigSpace N × ConfigSpace N =>
          (permAction π (shiftMap N (2 * r) Z.1), permAction π Z.2)) ''
            tableTangentBundle N := by
  ext ⟨X, V⟩
  simp only [mem_hardSphereTangentBundle_iff, Set.mem_iUnion, Set.mem_image,
    mem_tableTangentBundle_iff]
  constructor
  · rintro ⟨hX, hV⟩
    have hXdec := hX
    rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion] at hXdec
    rcases hXdec with ⟨π, Y, hY, rfl⟩
    refine ⟨π, ⟨Y, permAction π.symm V⟩, ⟨hY, ?_⟩, ?_⟩
    · rw [mem_tangentFiber_iff]
      refine ⟨hY, fun i hi heq => ?_⟩
      change Y i = Y ⟨i.1 + 1, hi⟩ at heq
      let i1 : Fin N := ⟨i.1 + 1, hi⟩
      have hne : π i1 ≠ π i := π.injective.ne (Fin.ne_of_gt (Nat.lt_succ_self i.1))
      have hgap : permAction π (shiftMap N (2 * r) Y) (π i1) -
          permAction π (shiftMap N (2 * r) Y) (π i) = 2 * r := by
        simp only [permAction_apply, shiftMap_apply, Equiv.symm_apply_apply]
        change Y ⟨i.1 + 1, hi⟩ + (((i.1 + 1 : ℕ) : ℝ) + 1) * (2 * r) -
            (Y i + ((i.1 : ℝ) + 1) * (2 * r)) = 2 * r
        rw [Nat.cast_add, Nat.cast_one, ← heq]
        ring
      have hV' := hV (π i1) (π i) hne hgap
      simpa only [permAction_apply, Equiv.symm_symm, Equiv.symm_apply_apply] using hV'
    · ext k <;> simp
  · rintro ⟨π, ⟨Y, W⟩, ⟨hY, hW⟩, hEq⟩
    have hX : X = permAction π (shiftMap N (2 * r) Y) := congrArg Prod.fst hEq.symm
    have hV : V = permAction π W := congrArg Prod.snd hEq.symm
    subst hX hV
    refine ⟨?_, fun a b hab hgap => ?_⟩
    · rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion]
      exact ⟨π, Y, hY, rfl⟩
    · let i := π.symm a
      let j := π.symm b
      have hij : i ≠ j := π.symm.injective.ne hab
      simp only [permAction_apply, shiftMap_apply] at hgap
      have hYmon : Monotone Y := mem_fundamentalTable_iff.mp hY
      have hj_lt_i : j < i := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exfalso
          have hYij := hYmon (le_of_lt hlt)
          have hij_r : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by
            exact_mod_cast (hlt : (i : ℕ) + 1 ≤ (j : ℕ))
          nlinarith
        · exact hgt
      have hi_eq : i.1 = j.1 + 1 := by
        by_contra hne
        have hgt2 : j.1 + 1 < i.1 := by omega
        have hYji := hYmon (le_of_lt hj_lt_i)
        have hgt_r : ((j : ℕ) + 2 : ℝ) ≤ (i : ℕ) := by exact_mod_cast hgt2
        nlinarith
      have hj1 : j.1 + 1 < N := by have hi2 := i.2; omega
      have hi' : i = ⟨j.1 + 1, hj1⟩ := Fin.ext hi_eq
      have hYeq : Y j = Y ⟨j.1 + 1, hj1⟩ := by
        have hij_eq : ((i : ℕ) : ℝ) = (j : ℕ) + 1 := by exact_mod_cast hi_eq
        have hgap' : Y i + ((i : ℕ) + 1 : ℝ) * (2 * r) -
            (Y j + ((j : ℕ) + 1 : ℝ) * (2 * r)) = 2 * r := hgap
        rw [hij_eq] at hgap'
        have hYj_eq : Y j = Y i := by linarith
        exact hYj_eq.trans (congrArg Y hi')
      have hW' := (mem_tangentFiber_iff.mp hW).2 j hj1 hYeq
      simpa only [permAction_apply, i, j, ← hi'] using hW'

/-- Full-table good initial data
$\mathcal{G}_{\mathcal{P}_r} := \bigcup_{\pi \in \mathfrak{s}(N)}
(\pi \circ S_{2r}, \pi)(\mathcal{G}) \subset T\mathcal{P}_r$. -/
noncomputable def hardSphereGoodInitialData (N : ℕ) (r : ℝ) :
    Set (ConfigSpace N × ConfigSpace N) :=
  ⋃ π : Equiv.Perm (Fin N),
    (fun Z : ConfigSpace N × ConfigSpace N =>
      (permAction π (shiftMap N (2 * r) Z.1), permAction π Z.2)) '' goodInitialData N

@[simp]
theorem mem_hardSphereGoodInitialData_iff {N : ℕ} {r : ℝ}
    {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ hardSphereGoodInitialData N r ↔
      ∃ π : Equiv.Perm (Fin N), ∃ W ∈ goodInitialData N,
        (permAction π (shiftMap N (2 * r) W.1), permAction π W.2) = Z := by
  simp [hardSphereGoodInitialData]

/-- $\mathcal{G}_{\mathcal{P}_r}$ is a subset of $T\mathcal{P}_r$ for $r > 0$. -/
theorem hardSphereGoodInitialData_subset_hardSphereTangentBundle {N : ℕ} {r : ℝ} (hr : 0 < r) :
    hardSphereGoodInitialData N r ⊆ hardSphereTangentBundle N r := by
  rw [hardSphereTangentBundle_eq_iUnion_perm hr]
  refine Set.iUnion_mono fun π => Set.image_mono (goodInitialData_subset_tableTangentBundle N)

/-- $\mathcal{G}_{\mathcal{P}_r}$ is Borel measurable in $\mathbb{R}^{2N}$. -/
theorem measurableSet_hardSphereGoodInitialData (N : ℕ) (r : ℝ) :
    MeasurableSet (hardSphereGoodInitialData N r) := by
  refine MeasurableSet.iUnion fun π => ?_
  let f : ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun Z => (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)
  have himg : (fun Z : ConfigSpace N × ConfigSpace N =>
      (permAction π (shiftMap N (2 * r) Z.1), permAction π Z.2)) '' goodInitialData N =
      f ⁻¹' goodInitialData N := by
    ext ⟨X, V⟩
    simp only [Set.mem_image, Set.mem_preimage, f]
    constructor
    · rintro ⟨⟨Y, W⟩, hG, hEq⟩
      have hX : X = permAction π (shiftMap N (2 * r) Y) := congrArg Prod.fst hEq.symm
      have hV : V = permAction π W := congrArg Prod.snd hEq.symm
      simpa [hX, hV, shiftMap_neg_add_self] using hG
    · intro hG
      refine ⟨f (X, V), hG, ?_⟩
      ext k <;> simp [f]
  rw [himg]
  exact (measurableSet_goodInitialData N).preimage
    (((continuous_shiftMap N _).comp
      ((continuous_permAction π.symm).comp continuous_fst)).prodMk
      ((continuous_permAction π.symm).comp continuous_snd)).measurable

/-- $\mathcal{G}_{\mathcal{P}_r}$ has full Liouville measure in $T\mathcal{P}_r$ for $r > 0$. -/
theorem hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData {N : ℕ} {r : ℝ} (hr : 0 < r) :
    hardSphereLiouvilleMeasure N r (hardSphereGoodInitialData N r)ᶜ = 0 := by
  rw [hardSphereLiouvilleMeasure_def,
    Measure.restrict_apply (measurableSet_hardSphereGoodInitialData N r).compl]
  let f : Equiv.Perm (Fin N) → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun π Z => (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)
  have hf_mp : ∀ π, MeasurePreserving (f π) (volume.prod volume) (volume.prod volume) := fun π =>
    ((measurePreserving_shiftMap N (-(2 * r))).comp
      (measurePreserving_permAction π.symm)).prod (measurePreserving_permAction π.symm)
  have hsub : (hardSphereGoodInitialData N r)ᶜ ∩ hardSphereTangentBundle N r ⊆
      ⋃ π : Equiv.Perm (Fin N), f π ⁻¹' badInitialData N := by
    rintro ⟨X, V⟩ ⟨hnotG, hT⟩
    rw [hardSphereTangentBundle_eq_iUnion_perm hr, Set.mem_iUnion] at hT
    rcases hT with ⟨π, ⟨Y, W⟩, hYW, hEq⟩
    have hX : X = permAction π (shiftMap N (2 * r) Y) := congrArg Prod.fst hEq.symm
    have hV : V = permAction π W := congrArg Prod.snd hEq.symm
    have hf_eq : f π (X, V) = (Y, W) := by
      ext k <;> simp [f, hX, hV]
    rw [Set.mem_iUnion]
    refine ⟨π, ?_⟩
    rw [Set.mem_preimage, hf_eq, badInitialData_def]
    refine ⟨hYW, fun hG => hnotG ?_⟩
    rw [hardSphereGoodInitialData, Set.mem_iUnion]
    exact ⟨π, (Y, W), hG, hEq⟩
  have hzero : (volume.prod volume) (⋃ π : Equiv.Perm (Fin N), f π ⁻¹' badInitialData N) = 0 := by
    refine measure_iUnion_null fun π => ?_
    rw [(hf_mp π).measure_preimage (measurableSet_badInitialData N).nullMeasurableSet]
    exact volume_badInitialData_eq_zero N
  exact measure_mono_null hsub hzero

end

end Papers.arxiv_2311_00446
