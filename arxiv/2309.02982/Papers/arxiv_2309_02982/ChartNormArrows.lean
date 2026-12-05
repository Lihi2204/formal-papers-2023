module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02982.KingModuli
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Normalized Arrow Coordinates on Undeformed GIT Charts

Formalizes the affine coordinate rings `reconChartAway k p hp c` of the standard basic open charts
`V^1_{i,j}, V^2_{i,j}, V^3_{i,j}` on `moduliRecon k p hp`, together with the normalized arrow
coordinates `reconNormArrow` and their tree-trivialization, 2-cycle, canonical arm-product, and
general monomial factorization identities (`arXiv:2309.02982`, §3) over any commutative ring `k`,
under standard Lean axioms.

## Main declarations

* `reconChartAway`: homogeneous localization `(reconSemiInvRing k p hp)_{(s_c)}` at the standard
  chart section `chartSectionRecon k p hp c`.
* `undeformedChartCofactor`, `undeformedChartArrowNum_isWeightedHomogeneous`: vertex cofactor
  polynomials and weighted homogeneity of normalized arrow numerators.
* `reconNormArrow`, `reconNormArrow_of_mem_chartTreeArrows`, `reconNormArrow_twoCycle`,
  `reconNormArrow_downProd_mainArm`, `reconNormArrow_canonicalRel`,
  `reconNormArrow_prod_monomial`: normalized arrow coordinates on `reconChartAway` and their
  relations.

## Source correspondence

Compiled `DEFORMATIONS_AND_SIMULTANEOUS_RESOLUTION_OF_DETERMINANTAL_SURFACES.tex`
(`arXiv:2309.02982v2`):
* `\label{hypersurfaces}` (Proposition 3.2, normalized arrow coordinates): `reconChartAway`,
  `reconNormArrow`, `reconNormArrow_twoCycle`, `reconNormArrow_canonicalRel`,
  `reconNormArrow_prod_monomial`.
-/

public section

namespace Papers.arxiv_2309_02982

open HomogeneousLocalization

universe u

section LocalUnfoldAPI

private theorem dVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    dVar k s j = MvPolynomial.X (.inl ⟨s, j⟩) := rfl
private theorem uVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    uVar k s j = MvPolynomial.X (.inr ⟨s, j⟩) := rfl
private theorem twoCycle_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3)
    (j : Fin (p s)) : twoCycle k s j = dVar k s j * uVar k s j := rfl
private theorem downPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl
private theorem doubledArrowTail_inl {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowTail p (.inl a) = arrowSource p a.1 a.2 := rfl
private theorem doubledArrowTail_inr {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowTail p (.inr a) = arrowTarget p a.1 a.2 := rfl
private theorem doubledArrowHead_inl {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowHead p (.inl a) = arrowTarget p a.1 a.2 := rfl
private theorem doubledArrowHead_inr {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowHead p (.inr a) = arrowSource p a.1 a.2 := rfl
private theorem vertexWeight_eq {p : Fin 3 → ℕ} (v : StarVertex p) :
    vertexWeight p v = Pi.single v 1 := rfl
private theorem arrowWeight_eq (p : Fin 3 → ℕ) (e : DoubledArrow p) :
    arrowWeight p e =
      vertexWeight p (doubledArrowHead p e) - vertexWeight p (doubledArrowTail p e) := rfl
private theorem monomialWeight_eq (p : Fin 3 → ℕ) (d : DoubledArrow p →₀ ℕ) :
    monomialWeight p d = Finsupp.weight (R := ℕ) (arrowWeight p) d := rfl

private theorem sum_vertexWeight_sub_top (p : Fin 3 → ℕ) :
    ∑ v : StarVertex p, (vertexWeight p v - vertexWeight p .top) = kingWeight p := by
  funext w
  rw [Finset.sum_apply]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ∑ v : StarVertex p, vertexWeight p v w = 1 := by
    rw [Finset.sum_eq_single w (fun _ _ hne ↦ by rw [vertexWeight_eq, Pi.single_eq_of_ne' hne])
      (fun h ↦ absurd (Finset.mem_univ w) h), vertexWeight_eq, Pi.single_eq_same]
  rw [h1]
  by_cases hw : w = .top
  · subst hw
    rw [vertexWeight_eq, Pi.single_eq_same, mul_one, kingWeight_top]
    have hcard : 1 ≤ Fintype.card (StarVertex p) := Fintype.card_pos_iff.mpr ⟨.top⟩
    omega
  · rw [vertexWeight_eq, Pi.single_eq_of_ne hw, mul_zero, sub_zero, kingWeight_ne_top p hw]

end LocalUnfoldAPI

/-! ### Normalized Arrow Coordinates in `reconChartAway` -/

section NormalizedArrows

/-- Homogeneous localization `(reconSemiInvRing k p hp)_{(s_c)}` at the standard chart section
`chartSectionRecon k p hp c`. -/
noncomputable abbrev reconChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) : Type u :=
  HomogeneousLocalization.Away (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)

/-- Cofactor polynomial `∏_{w ≠ v} P_{c,w}` complementary to `chartTreeVertexPoly k p hp c v`
inside `chartSectionPoly k p hp c`. -/
@[expose] noncomputable def undeformedChartCofactor (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) : repCoordRing k p :=
  ∏ w ∈ Finset.univ.erase v, chartTreeVertexPoly k p hp c w

/-- Definitional unfolding of `undeformedChartCofactor`. -/
theorem undeformedChartCofactor_def (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    undeformedChartCofactor k p hp c v =
      ∏ w ∈ Finset.univ.erase v, chartTreeVertexPoly k p hp c w := rfl

private theorem chartTreeVertexPoly_mul_undeformedChartCofactor (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    chartTreeVertexPoly k p hp c v * undeformedChartCofactor k p hp c v =
      chartSectionPoly k p hp c := by
  rw [undeformedChartCofactor_def, chartSectionPoly_def]
  exact Finset.mul_prod_erase Finset.univ (fun w ↦ chartTreeVertexPoly k p hp c w)
    (Finset.mem_univ v)

private theorem undeformedChartCofactor_isWeightedHomogeneous (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    (undeformedChartCofactor k p hp c v).IsWeightedHomogeneous (arrowWeight p)
      (∑ w ∈ Finset.univ.erase v, (vertexWeight p w - vertexWeight p .top)) := by
  rw [undeformedChartCofactor_def]
  exact MvPolynomial.IsWeightedHomogeneous.prod (Finset.univ.erase v) _ _ fun w _ ↦
    chartTreeVertexPoly_isWeightedHomogeneous k p hp c w

/-- Normalized arrow numerator `P_{c, t(e)} * x_e * cofactor_{c, h(e)}` is weighted homogeneous
of weight `1 • kingWeight p`. -/
theorem undeformedChartArrowNum_isWeightedHomogeneous (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (e : DoubledArrow p) :
    (chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e *
        undeformedChartCofactor k p hp c (doubledArrowHead p e)).IsWeightedHomogeneous
      (arrowWeight p) (1 • kingWeight p) := by
  have hw :
      (vertexWeight p (doubledArrowTail p e) - vertexWeight p .top) + arrowWeight p e +
          ∑ w ∈ Finset.univ.erase (doubledArrowHead p e),
            (vertexWeight p w - vertexWeight p .top) =
        1 • kingWeight p := by
    rw [arrowWeight_eq, one_smul, ← sum_vertexWeight_sub_top p,
      ← Finset.add_sum_erase Finset.univ (fun w ↦ vertexWeight p w - vertexWeight p .top)
        (Finset.mem_univ (doubledArrowHead p e))]
    abel
  rw [← hw]
  exact ((chartTreeVertexPoly_isWeightedHomogeneous k p hp c _).mul
    (MvPolynomial.isWeightedHomogeneous_X k _ e)).mul
    (undeformedChartCofactor_isWeightedHomogeneous k p hp c _)

/-- Normalized arrow element `P_{c, t(e)} * x_e * cofactor_{c, h(e)} / s_c` inside the chart
coordinate ring `reconChartAway k p hp c`. -/
@[expose] noncomputable def reconNormArrow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (e : DoubledArrow p) : reconChartAway k p hp c :=
  HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
    (chartSectionRecon_mem_one k p hp c) 1
    (reconSemiInvMk k hp (undeformedChartArrowNum_isWeightedHomogeneous k p hp c e))
    (reconSemiInvMk_mem k hp _)

/-- Definitional unfolding of `reconNormArrow`. -/
theorem reconNormArrow_def (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) (e : DoubledArrow p) :
    reconNormArrow k p hp c e =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) 1
        (reconSemiInvMk k hp (undeformedChartArrowNum_isWeightedHomogeneous k p hp c e))
        (reconSemiInvMk_mem k hp _) := rfl

/-- Any spanning-tree arrow `e ∈ chartTreeArrows p c` normalizes to `1` on chart `c`. -/
@[simp] theorem reconNormArrow_of_mem_chartTreeArrows (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {e : DoubledArrow p} (he : e ∈ chartTreeArrows p c) :
    reconNormArrow k p hp c e = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [reconNormArrow_def, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  have hnum :
      reconSemiInvMk k hp (undeformedChartArrowNum_isWeightedHomogeneous k p hp c e) =
        chartSectionRecon k p hp c := by
    apply Subtype.ext
    rw [reconSemiInvMk_val, chartSectionRecon_val]
    congr 1
    rw [chartTreeVertexPoly_mul_treeArrow k p hp c he,
      chartTreeVertexPoly_mul_undeformedChartCofactor]
  rw [hnum]
  convert Localization.mk_self (⟨chartSectionRecon k p hp c, Submonoid.mem_powers _⟩ :
    Submonoid.powers (chartSectionRecon k p hp c))
  exact pow_one _

/-- Multiplying the normalized downward and upward arrows of a 2-cycle yields the canonical
degree-zero 2-cycle fraction in `reconChartAway k p hp c`. -/
theorem reconNormArrow_twoCycle (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    reconNormArrow k p hp c (.inl ⟨s, j⟩) * reconNormArrow k p hp c (.inr ⟨s, j⟩) =
      HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
        (Submonoid.powers (chartSectionRecon k p hp c))
        ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s j)
            (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s j),
          reconSemiInvMk_mem k hp _⟩ := by
  apply HomogeneousLocalization.val_injective
  rw [reconNormArrow_def, reconNormArrow_def, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_fromZeroRingHom, Localization.mk_mul,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, pow_one, reconSemiInvMk_val,
    chartSectionRecon_val, ← map_mul]
  congr 1
  rw [doubledArrowTail_inl, doubledArrowHead_inl, doubledArrowTail_inr, doubledArrowHead_inr,
    ← dVar_eq, ← uVar_eq]
  dsimp only
  have h1 := chartTreeVertexPoly_mul_undeformedChartCofactor k p hp c (arrowSource p s j)
  have h2 := chartTreeVertexPoly_mul_undeformedChartCofactor k p hp c (arrowTarget p s j)
  calc
    chartTreeVertexPoly k p hp c (arrowSource p s j) * dVar k s j *
        undeformedChartCofactor k p hp c (arrowTarget p s j) *
        (chartTreeVertexPoly k p hp c (arrowTarget p s j) * uVar k s j *
          undeformedChartCofactor k p hp c (arrowSource p s j))
        = twoCycle k s j *
            ((chartTreeVertexPoly k p hp c (arrowSource p s j) *
              undeformedChartCofactor k p hp c (arrowSource p s j)) *
            (chartTreeVertexPoly k p hp c (arrowTarget p s j) *
              undeformedChartCofactor k p hp c (arrowTarget p s j))) := by
          rw [twoCycle_eq]; ring
    _ = twoCycle k s j * (chartSectionPoly k p hp c * chartSectionPoly k p hp c) := by
          rw [h1, h2]
    _ = chartSectionPoly k p hp c * chartSectionPoly k p hp c * twoCycle k s j := by ring

/-- Along the main arm `c.mainArm`, the product of all normalized downward arrows is `1`. -/
theorem reconNormArrow_downProd_mainArm (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    ∏ j : Fin (p c.mainArm), reconNormArrow k p hp c (.inl ⟨c.mainArm, j⟩) = 1 :=
  Finset.prod_eq_one fun j _ ↦ reconNormArrow_of_mem_chartTreeArrows k p hp c (by
    rw [mem_chartTreeArrows_inl, ChartIndex.cutIdx_mainArm]; exact j.isLt)

private theorem undeformedChartDownArm_isWeightedHomogeneous (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) :
    (downPoly k p s * undeformedChartCofactor k p hp c .bot).IsWeightedHomogeneous
      (arrowWeight p) (1 • kingWeight p) := by
  have hw :
      (vertexWeight p .bot - vertexWeight p .top) +
          ∑ w ∈ Finset.univ.erase .bot, (vertexWeight p w - vertexWeight p .top) =
        1 • kingWeight p := by
    rw [one_smul, ← sum_vertexWeight_sub_top p,
      ← Finset.add_sum_erase Finset.univ (fun w ↦ vertexWeight p w - vertexWeight p .top)
        (Finset.mem_univ (.bot : StarVertex p))]
  rw [← hw]
  exact (downPoly_isWeightedHomogeneous k (hp s)).mul
    (undeformedChartCofactor_isWeightedHomogeneous k p hp c .bot)

private theorem prod_downSeg_arrowNum (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) :
    ∀ (m : ℕ), 0 < m → m ≤ p s →
      (∏ j ∈ Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m),
          (chartTreeVertexPoly k p hp c (doubledArrowTail p (.inl ⟨s, j⟩)) *
            MvPolynomial.X (.inl ⟨s, j⟩) *
            undeformedChartCofactor k p hp c (doubledArrowHead p (.inl ⟨s, j⟩)))) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m), dVar k s j) *
          undeformedChartCofactor k p hp c (armVertex p s m) *
          chartSectionPoly k p hp c ^ (m - 1)
  | 0, hm, _ => absurd hm (Nat.not_lt_zero 0)
  | 1, _, hm => by
    have hset : Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < 1) = {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.prod_singleton, Finset.prod_singleton, Nat.sub_self, pow_zero, mul_one,
      doubledArrowTail_inl, doubledArrowHead_inl, arrowSource_zero p s hm,
      chartTreeVertexPoly_top, one_mul, dVar_eq, arrowTarget_eq_armVertex]
  | m + 2, _, hm => by
    have hset : Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 2) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m + 1, hm⟩ : Fin (p s)) ∉
        Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 1) := by simp
    have ih := prod_downSeg_arrowNum k p hp c s (m + 1) (Nat.succ_pos m) (Nat.le_of_succ_le hm)
    rw [hset, Finset.prod_insert hnot, Finset.prod_insert hnot, ih]
    simp only [doubledArrowTail_inl, doubledArrowHead_inl, arrowSource_eq_armVertex,
      arrowTarget_eq_armVertex, ← dVar_eq, Nat.add_sub_cancel]
    have hcf := chartTreeVertexPoly_mul_undeformedChartCofactor k p hp c (armVertex p s (m + 1))
    calc
      chartTreeVertexPoly k p hp c (armVertex p s (m + 1)) * dVar k s ⟨m + 1, hm⟩ *
          undeformedChartCofactor k p hp c (armVertex p s (m + 1 + 1)) *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 1), dVar k s j) *
            undeformedChartCofactor k p hp c (armVertex p s (m + 1)) *
            chartSectionPoly k p hp c ^ m)
          = (dVar k s ⟨m + 1, hm⟩ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 1), dVar k s j) *
            undeformedChartCofactor k p hp c (armVertex p s (m + 1 + 1)) *
            (chartSectionPoly k p hp c ^ m *
              (chartTreeVertexPoly k p hp c (armVertex p s (m + 1)) *
                undeformedChartCofactor k p hp c (armVertex p s (m + 1)))) := by ring
      _ = (dVar k s ⟨m + 1, hm⟩ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < m + 1), dVar k s j) *
            undeformedChartCofactor k p hp c (armVertex p s (m + 1 + 1)) *
            (chartSectionPoly k p hp c ^ m * chartSectionPoly k p hp c) := by rw [hcf]
      _ = _ := by rw [← pow_succ, show m + 2 - 1 = m + 1 by omega]

private theorem reconNormArrow_downProd_eq_awayMk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) :
    ∏ j : Fin (p s), reconNormArrow k p hp c (.inl ⟨s, j⟩) =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) 1
        (reconSemiInvMk k hp (undeformedChartDownArm_isWeightedHomogeneous k p hp c s))
        (reconSemiInvMk_mem k hp _) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_prod]
  simp only [HomogeneousLocalization.algebraMap_apply, reconNormArrow_def,
    HomogeneousLocalization.Away.val_mk, pow_one]
  rw [Localization.mk_prod, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  apply Subtype.ext
  have hden :
      ((∏ _j : Fin (p s), (⟨chartSectionRecon k p hp c, ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (chartSectionRecon k p hp c)) :
          Submonoid.powers (chartSectionRecon k p hp c)) : reconSemiInvRing k p hp) =
        chartSectionRecon k p hp c ^ p s := by
    rw [SubmonoidClass.coe_finsetProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnum :
      ((∏ j : Fin (p s), reconSemiInvMk k hp
          (undeformedChartArrowNum_isWeightedHomogeneous k p hp c (.inl ⟨s, j⟩)) :
          reconSemiInvRing k p hp) : mathscrR k p) =
        mathscrRMk k p (∏ j : Fin (p s),
          (chartTreeVertexPoly k p hp c (doubledArrowTail p (.inl ⟨s, j⟩)) *
            MvPolynomial.X (.inl ⟨s, j⟩) *
            undeformedChartCofactor k p hp c (doubledArrowHead p (.inl ⟨s, j⟩)))) := by
    rw [SubmonoidClass.coe_finsetProd, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ reconSemiInvMk_val k hp _
  simp only [Subalgebra.coe_mul, hden, Subalgebra.coe_pow, hnum, reconSemiInvMk_val,
    chartSectionRecon_val, ← map_pow, ← map_mul]
  congr 1
  have hprod := prod_downSeg_arrowNum k p hp c s (p s) (hp s) le_rfl
  have hfilt : Finset.univ.filter (fun j : Fin (p s) ↦ j.1 < p s) = Finset.univ := by
    ext j; simp
  rw [hfilt, armVertex_self p s (hp s), ← downPoly_eq] at hprod
  rw [hprod]
  calc
    chartSectionPoly k p hp c *
        (downPoly k p s * undeformedChartCofactor k p hp c .bot *
          chartSectionPoly k p hp c ^ (p s - 1))
        = (chartSectionPoly k p hp c * chartSectionPoly k p hp c ^ (p s - 1)) *
            (downPoly k p s * undeformedChartCofactor k p hp c .bot) := by ring
    _ = chartSectionPoly k p hp c ^ p s *
           (downPoly k p s * undeformedChartCofactor k p hp c .bot) := by
        rw [← pow_succ', Nat.sub_add_cancel (hp s)]

/-- Canonical relation `D₁ - D₂ + D₃ = 0` among the normalized downward arm products on chart
`c`. -/
theorem reconNormArrow_canonicalRel (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (c : ChartIndex p) :
    (∏ j : Fin (p 0), reconNormArrow k p hp c (.inl ⟨0, j⟩)) -
        (∏ j : Fin (p 1), reconNormArrow k p hp c (.inl ⟨1, j⟩)) +
        (∏ j : Fin (p 2), reconNormArrow k p hp c (.inl ⟨2, j⟩)) =
      0 := by
  rw [reconNormArrow_downProd_eq_awayMk k p hp c 0,
    reconNormArrow_downProd_eq_awayMk k p hp c 1,
    reconNormArrow_downProd_eq_awayMk k p hp c 2]
  have hadd :
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) 1
          (reconSemiInvMk k hp (undeformedChartDownArm_isWeightedHomogeneous k p hp c 0))
          (reconSemiInvMk_mem k hp _) +
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) 1
          (reconSemiInvMk k hp (undeformedChartDownArm_isWeightedHomogeneous k p hp c 2))
          (reconSemiInvMk_mem k hp _) =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) 1
        (reconSemiInvMk k hp (undeformedChartDownArm_isWeightedHomogeneous k p hp c 1))
        (reconSemiInvMk_mem k hp _) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.add_mk_self]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_add, reconSemiInvMk_val, ← map_add]
    have hrel :
        downPoly k p 0 * undeformedChartCofactor k p hp c .bot +
            downPoly k p 2 * undeformedChartCofactor k p hp c .bot =
          downPoly k p 1 * undeformedChartCofactor k p hp c .bot +
            canonicalRelPoly k p * undeformedChartCofactor k p hp c .bot := by
      rw [canonicalRelPoly_def]; ring
    rw [hrel, map_add, map_mul, map_mul,
      show mathscrRMk k p (canonicalRelPoly k p) = 0 from
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl),
      zero_mul, add_zero]
  exact (sub_add_eq_add_sub _ _ _).trans (by rw [hadd, sub_self])

private theorem chartTreeVertexPoly_tail_eq_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    chartTreeVertexPoly k p hp c v =
      ∏ w ∈ Finset.univ.erase .top,
        if w = v then chartTreeVertexPoly k p hp c w else 1 := by
  by_cases hv : v = .top
  · subst hv
    rw [chartTreeVertexPoly_top]
    symm
    exact Finset.prod_eq_one fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hw)
  · symm
    rw [Finset.prod_ite_eq']
    simp [Finset.mem_erase, hv]

private theorem undeformedChartCofactor_eq_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (v : StarVertex p) :
    undeformedChartCofactor k p hp c v =
      ∏ w ∈ Finset.univ.erase .top,
        if w = v then 1 else chartTreeVertexPoly k p hp c w := by
  rw [undeformedChartCofactor_def]
  have htop :
      ∏ w ∈ Finset.univ.erase v, chartTreeVertexPoly k p hp c w =
        ∏ w ∈ (Finset.univ.erase v).erase .top, chartTreeVertexPoly k p hp c w := by
    by_cases hmem : (.top : StarVertex p) ∈ Finset.univ.erase v
    · rw [← Finset.mul_prod_erase _ _ hmem, chartTreeVertexPoly_top, one_mul]
    · rw [Finset.erase_eq_of_notMem hmem]
  rw [htop, Finset.erase_right_comm]
  symm
  calc
    ∏ w ∈ Finset.univ.erase .top, (if w = v then 1 else chartTreeVertexPoly k p hp c w)
        = ∏ w ∈ (Finset.univ.erase .top).filter (fun w ↦ w ≠ v),
            chartTreeVertexPoly k p hp c w := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    _ = ∏ w ∈ (Finset.univ.erase .top).erase v, chartTreeVertexPoly k p hp c w := by
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext w; simp [Finset.mem_erase, and_comm]

private theorem chartSectionPoly_eq_prod_erase_top (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    chartSectionPoly k p hp c =
      ∏ w ∈ Finset.univ.erase .top, chartTreeVertexPoly k p hp c w := by
  rw [chartSectionPoly_def,
    ← Finset.mul_prod_erase Finset.univ (fun w ↦ chartTreeVertexPoly k p hp c w)
      (Finset.mem_univ (.top : StarVertex p)),
    chartTreeVertexPoly_top, one_mul]

private theorem prod_arrowNum_mul_chartSectionPoly_pow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (d : DoubledArrow p →₀ ℕ) (n : ℕ)
    (hd : monomialWeight p d = n • kingWeight p) :
    (∏ e ∈ d.support,
        (chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e *
            undeformedChartCofactor k p hp c (doubledArrowHead p e)) ^ d e) *
        chartSectionPoly k p hp c ^ n =
      MvPolynomial.monomial d 1 * chartSectionPoly k p hp c ^ (d.sum fun _ m ↦ m) := by
  classical
  let S₀ : Finset (StarVertex p) := Finset.univ.erase .top
  let P : StarVertex p → repCoordRing k p := chartTreeVertexPoly k p hp c
  have hsplit :
      ∏ e ∈ d.support,
          (P (doubledArrowTail p e) * MvPolynomial.X e *
              undeformedChartCofactor k p hp c (doubledArrowHead p e)) ^ d e =
        MvPolynomial.monomial d 1 *
          (∏ e ∈ d.support, P (doubledArrowTail p e) ^ d e) *
          (∏ e ∈ d.support, undeformedChartCofactor k p hp c (doubledArrowHead p e) ^ d e) := by
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    ring
  have htail :
      ∏ e ∈ d.support, P (doubledArrowTail p e) ^ d e =
        ∏ w ∈ S₀, P w ^ (∑ e ∈ d.support, if w = doubledArrowTail p e then d e else 0) := by
    calc
      ∏ e ∈ d.support, P (doubledArrowTail p e) ^ d e
          = ∏ e ∈ d.support, ∏ w ∈ S₀,
              (if w = doubledArrowTail p e then P w else 1) ^ d e := by
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            dsimp only [P]
            rw [chartTreeVertexPoly_tail_eq_prod k p hp c, ← Finset.prod_pow]
      _ = ∏ w ∈ S₀, ∏ e ∈ d.support,
            P w ^ (if w = doubledArrowTail p e then d e else 0) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
      _ = ∏ w ∈ S₀, P w ^ (∑ e ∈ d.support, if w = doubledArrowTail p e then d e else 0) :=
          Finset.prod_congr rfl fun w _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  have hhead :
      ∏ e ∈ d.support, undeformedChartCofactor k p hp c (doubledArrowHead p e) ^ d e =
        ∏ w ∈ S₀, P w ^ (∑ e ∈ d.support, if w = doubledArrowHead p e then 0 else d e) := by
    calc
      ∏ e ∈ d.support, undeformedChartCofactor k p hp c (doubledArrowHead p e) ^ d e
          = ∏ e ∈ d.support, ∏ w ∈ S₀,
              (if w = doubledArrowHead p e then 1 else P w) ^ d e := by
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            rw [undeformedChartCofactor_eq_prod k p hp c, ← Finset.prod_pow]
      _ = ∏ w ∈ S₀, ∏ e ∈ d.support,
            P w ^ (if w = doubledArrowHead p e then 0 else d e) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
      _ = ∏ w ∈ S₀, P w ^ (∑ e ∈ d.support, if w = doubledArrowHead p e then 0 else d e) :=
          Finset.prod_congr rfl fun w _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  rw [hsplit, htail, hhead, chartSectionPoly_eq_prod_erase_top k p hp c, ← Finset.prod_pow,
    ← Finset.prod_pow, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  rw [← pow_add, ← pow_add]
  congr 1
  have hwne : w ≠ .top := Finset.ne_of_mem_erase hw
  have hwt := congrFun hd w
  rw [monomialWeight_eq, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at hwt
  simp only [Pi.smul_apply, nsmul_eq_mul, kingWeight_ne_top p hwne, mul_one, arrowWeight_eq,
    Pi.sub_apply, vertexWeight_eq, Pi.single_apply, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib] at hwt
  have htot :
      (∑ e ∈ d.support, if w = doubledArrowHead p e then d e else 0) +
          (∑ e ∈ d.support, if w = doubledArrowHead p e then 0 else d e) =
        d.sum fun _ m ↦ m := by
    rw [← Finset.sum_add_distrib, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> omega
  have hwt' :
      ((∑ e ∈ d.support, if w = doubledArrowHead p e then d e else 0 : ℕ) : ℤ) -
          ((∑ e ∈ d.support, if w = doubledArrowTail p e then d e else 0 : ℕ) : ℤ) =
        (n : ℤ) := by
    push_cast
    exact hwt
  omega

/-- Product of normalized arrow coordinates indexed by an exponent vector `d` of character
weight `n • kingWeight p` equals the homogeneous fraction `x^d / s_c^n`. -/
theorem reconNormArrow_prod_monomial (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (d : DoubledArrow p →₀ ℕ) (n : ℕ)
    (hd : monomialWeight p d = n • kingWeight p) :
    d.prod (fun e m ↦ reconNormArrow k p hp c e ^ m) =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) n
        (reconSemiInvMk k hp (MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d 1
          (by rw [← monomialWeight_eq]; simpa only [smul_eq_mul, mul_one] using hd)))
        (reconSemiInvMk_mem k hp _) := by
  apply HomogeneousLocalization.val_injective
  rw [Finsupp.prod, ← HomogeneousLocalization.algebraMap_apply, map_prod,
    HomogeneousLocalization.Away.val_mk]
  simp only [HomogeneousLocalization.algebraMap_apply, map_pow, reconNormArrow_def,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow, pow_one]
  rw [Localization.mk_prod, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  apply Subtype.ext
  have hden :
      ((∏ e ∈ d.support, (⟨chartSectionRecon k p hp c, ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (chartSectionRecon k p hp c)) ^ d e :
          Submonoid.powers (chartSectionRecon k p hp c)) : reconSemiInvRing k p hp) =
        chartSectionRecon k p hp c ^ (d.sum fun _ m ↦ m) := by
    rw [SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow]
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  have hnum :
      ((∏ e ∈ d.support,
          reconSemiInvMk k hp (undeformedChartArrowNum_isWeightedHomogeneous k p hp c e) ^
            d e : reconSemiInvRing k p hp) : mathscrR k p) =
        mathscrRMk k p (∏ e ∈ d.support,
          (chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e *
            undeformedChartCofactor k p hp c (doubledArrowHead p e)) ^ d e) := by
    rw [SubmonoidClass.coe_finsetProd, map_prod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [SubmonoidClass.coe_pow, map_pow, reconSemiInvMk_val]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hden, hnum, reconSemiInvMk_val,
    chartSectionRecon_val, ← map_pow, ← map_mul]
  congr 1
  rw [mul_comm, mul_comm (chartSectionPoly k p hp c ^ _)]
  exact prod_arrowNum_mul_chartSectionPoly_pow k p hp c d n hd

end NormalizedArrows

end Papers.arxiv_2309_02982
