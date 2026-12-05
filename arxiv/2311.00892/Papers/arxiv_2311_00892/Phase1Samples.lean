module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCUniformConvergence
public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.LayersAndBlocks
import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VC Dimension Bounds and Phase 1 Initial Sampling (`main.tex` §4.1 & §4.5)

Formalizes the VC-dimension bounds for affine subspaces and hyperplanes (`main.tex:962–963, 1374`),
the finite-domain VC uniform convergence bridge via `CslibFrontier`, the Phase 1 bad-event bounds
(clean-block sample agreement, spanning bases from fullness, and `τ`-goodness, `main.tex:926–974`),
and the invertible change of basis aligning sampled basis vectors with the standard basis
(`main.tex:975–988`).

## Main results

* `vcDim_affineSubspaces_le`: affine subspaces of `ℝ^k` have VC dimension at most `k + 1`
  (`main.tex:962–963`).
* `vcDim_hyperplanes_le`: hyperplane agreement classes `{q ∈ W₀ | ⟪y, u q⟫ = a q}` have VC
  dimension at most `k + 1` (`main.tex:1374`).
* `prob_vc_uniform_deviation_le` & `prob_not_isTauGoodLayer_le`: finite-domain uniform-sampling
  VC deviation bounds (`main.tex:953–969`).
* `prob_not_span_layer_le`: Phase 1 spanning-basis failure probability bound (`main.tex:938–951`).
* `prob_clean_block_sample_error_le`: Phase 1 clean-block sample error bound (`main.tex:931–936`).
* `exists_basis_change_eq_std`: invertible change of basis preserving `U * Wᵀ` (`main.tex:979–981`).
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix MeasureTheory Cslib.MachineLearning.PACLearning
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### VC dimension of affine subspaces and hyperplanes (`main.tex:962–963, 1374`) -/

/-- Concept class of affine subspaces of `EuclideanSpace ℝ (Fin k)` (`main.tex:962`). -/
def affineConceptClass (k : ℕ) :
    Cslib.MachineLearning.PACLearning.ConceptClass (EuclideanSpace ℝ (Fin k)) Bool :=
  {c | ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)), ∀ x, c x = true ↔ x ∈ A}

/-- **VC dimension of affine subspaces (`main.tex:962–963`)**: no set of `k + 2` points in `ℝ^k` can
be shattered by affine subspaces, because some point is an affine combination of the remaining
points. -/
theorem vcDim_affineSubspaces_le {k : ℕ} (W : Finset (EuclideanSpace ℝ (Fin k)))
    (hsh : Cslib.MachineLearning.PACLearning.SetShatters (affineConceptClass k) (W : Set _)) :
    W.card ≤ k + 1 := by
  classical
  by_contra hgt
  push Not at hgt
  let lift : EuclideanSpace ℝ (Fin k) → (Fin (k + 1) → ℝ) :=
    fun x => Fin.cons 1 (fun i => x.ofLp i)
  have hdep : ¬ LinearIndependent ℝ (fun w : W => lift w.1) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp [Fintype.card_coe] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, w₀, hw₀⟩ := hdep
  have hsum0 : ∑ w : W, c w = 0 := by
    have h0 := congrFun hsum 0
    simpa [lift, Finset.sum_apply] using h0
  have hsumV : ∑ w : W, c w • w.1 = 0 := by
    ext i
    have hi := congrFun hsum i.succ
    simpa [lift, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul] using hi
  let rest : Finset W := Finset.univ.erase w₀
  have hrestNe : rest.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_coe]
    omega
  obtain ⟨w₁, hw₁⟩ := hrestNe
  let α : W → ℝ := fun w => -(c w / c w₀)
  have hsumα : ∑ w ∈ rest, α w = 1 := by
    have h1 : c w₀ + ∑ w ∈ rest, c w = 0 := by
      rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ w₀)]
      exact hsum0
    have h2 : ∑ w ∈ rest, c w = -c w₀ := eq_neg_of_add_eq_zero_right h1
    calc ∑ w ∈ rest, α w
        = -(∑ w ∈ rest, c w) / c w₀ := by
          simp only [α, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      _ = -(-c w₀) / c w₀ := by rw [h2]
      _ = 1 := by rw [neg_neg, div_self hw₀]
  have hw₀eq : w₀.1 = ∑ w ∈ rest, α w • w.1 := by
    have h1 : c w₀ • w₀.1 + ∑ w ∈ rest, c w • w.1 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun w : W => c w • w.1) (Finset.mem_univ w₀)]
      exact hsumV
    have h2 : c w₀ • w₀.1 = - ∑ w ∈ rest, c w • w.1 := eq_neg_of_add_eq_zero_left h1
    calc w₀.1 = (c w₀)⁻¹ • (c w₀ • w₀.1) := by rw [inv_smul_smul₀ hw₀]
      _ = (c w₀)⁻¹ • (- ∑ w ∈ rest, c w • w.1) := by rw [h2]
      _ = ∑ w ∈ rest, α w • w.1 := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [smul_smul, ← neg_smul]; congr 1; simp only [α]; ring
  -- Apply shattering to the subset `(W : Set _) \ {w₀.1}`.
  obtain ⟨g, ⟨A, hA⟩, hgw⟩ := hsh ((W : Set _) \ {w₀.1}) Set.sdiff_subset
  have hmemRest : ∀ w ∈ rest, w.1 ∈ A := by
    intro w hw
    have hne : w.1 ≠ w₀.1 := fun heq => (Finset.mem_erase.1 hw).1 (Subtype.ext heq)
    have hmem : w.1 ∈ g ⁻¹' {true} ∩ (W : Set _) := by
      rw [hgw]; exact ⟨w.2, hne⟩
    exact (hA w.1).1 (Set.mem_singleton_iff.1 hmem.1)
  have hnotw₀ : w₀.1 ∉ A := by
    intro hmem
    have hmem' : w₀.1 ∈ g ⁻¹' {true} ∩ (W : Set _) := ⟨(hA w₀.1).2 hmem, w₀.2⟩
    rw [hgw] at hmem'
    exact hmem'.2 rfl
  have hw₁A : w₁.1 ∈ A := hmemRest w₁ hw₁
  have hdiff : w₀.1 -ᵥ w₁.1 = ∑ w ∈ rest, α w • (w.1 -ᵥ w₁.1) := by
    simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumα, one_smul,
      ← hw₀eq]
  have hdir : w₀.1 -ᵥ w₁.1 ∈ A.direction := by
    rw [hdiff]
    exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ (α w)
      ((AffineSubspace.vsub_right_mem_direction_iff_mem hw₁A w.1).2 (hmemRest w hw))
  exact hnotw₀ ((AffineSubspace.vsub_right_mem_direction_iff_mem hw₁A w₀.1).1 hdir)

/-- Concept class of hyperplane agreement sets `{q ∈ W₀ | ⟪y, u q⟫ = a q}` used in Lemma `lem:min`
(`main.tex:1374`). -/
def hyperplaneConceptClass {n k : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin k))
    (a : Fin n → ℝ) (W₀ : Finset (Fin n)) :
    Cslib.MachineLearning.PACLearning.ConceptClass (Fin n) Bool :=
  {c | ∃ y : EuclideanSpace ℝ (Fin k), ∀ q, c q = true ↔ (q ∈ W₀ ∧ ⟪y, u q⟫_ℝ = a q)}

/-- Membership characterization for `hyperplaneConceptClass`. -/
theorem mem_hyperplaneConceptClass_iff {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)}
    {a : Fin n → ℝ} {W₀ : Finset (Fin n)} {c : Fin n → Bool} :
    c ∈ hyperplaneConceptClass u a W₀ ↔
      ∃ y : EuclideanSpace ℝ (Fin k), ∀ q, c q = true ↔ (q ∈ W₀ ∧ ⟪y, u q⟫_ℝ = a q) := by
  rfl

/-- **VC dimension of hyperplane agreement sets (`main.tex:1374`)**: for fixed `u, a, W₀`, the
family `{W_{i, y}}_y` has VC dimension at most `k + 1`. -/
theorem vcDim_hyperplanes_le {n k : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin k))
    (a : Fin n → ℝ) (W₀ : Finset (Fin n)) (S : Finset (Fin n))
    (hsh : Cslib.MachineLearning.PACLearning.SetShatters (hyperplaneConceptClass u a W₀)
      (S : Set (Fin n))) :
    S.card ≤ k + 1 := by
  classical
  by_contra hgt
  push Not at hgt
  let lift : Fin n → (Fin (k + 1) → ℝ) := fun q => Fin.cons (a q) (fun i => (u q).ofLp i)
  have hdep : ¬ LinearIndependent ℝ (fun q : S => lift q.1) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp [Fintype.card_coe] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, q₀, hq₀⟩ := hdep
  have hsumA : ∑ q : S, c q * a q.1 = 0 := by
    have h0 := congrFun hsum 0
    simpa [lift, Finset.sum_apply, smul_eq_mul] using h0
  have hsumU : ∑ q : S, c q • u q.1 = 0 := by
    ext i
    have hi := congrFun hsum i.succ
    simpa [lift, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul] using hi
  -- Shattering on `(S : Set _)` shows `q₀.1 ∈ W₀`.
  obtain ⟨gAll, ⟨_, hyAll⟩, hAll⟩ := hsh (S : Set (Fin n)) Set.Subset.rfl
  have hq₀W₀ : q₀.1 ∈ W₀ := by
    have hmem : q₀.1 ∈ gAll ⁻¹' {true} ∩ (S : Set (Fin n)) := by rw [hAll]; exact q₀.2
    exact ((hyAll q₀.1).1 (Set.mem_singleton_iff.1 hmem.1)).1
  -- Shattering on `(S : Set _) \ {q₀.1}` gives `y` agreeing on `S \ {q₀}` and disagreeing on `q₀`.
  obtain ⟨g, ⟨y, hy⟩, hg⟩ := hsh ((S : Set (Fin n)) \ {q₀.1}) Set.sdiff_subset
  have hEqRest : ∀ q ∈ Finset.univ.erase q₀, ⟪y, u q.1⟫_ℝ = a q.1 := by
    intro q hq
    have hne : q.1 ≠ q₀.1 := fun heq => (Finset.mem_erase.1 hq).1 (Subtype.ext heq)
    have hmem : q.1 ∈ g ⁻¹' {true} ∩ (S : Set (Fin n)) := by rw [hg]; exact ⟨q.2, hne⟩
    exact ((hy q.1).1 (Set.mem_singleton_iff.1 hmem.1)).2
  have hTotal : ∑ q : S, c q * (⟪y, u q.1⟫_ℝ - a q.1) = 0 := by
    have h1 : ∑ q : S, c q * ⟪y, u q.1⟫_ℝ = ⟪y, ∑ q : S, c q • u q.1⟫_ℝ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [real_inner_smul_right]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, hsumU, inner_zero_right, hsumA, sub_self]
  have hSingle : c q₀ * (⟪y, u q₀.1⟫_ℝ - a q₀.1) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun q : S => c q * (⟪y, u q.1⟫_ℝ - a q.1))
      (Finset.mem_univ q₀)] at hTotal
    have hrest0 : ∑ q ∈ Finset.univ.erase q₀, c q * (⟪y, u q.1⟫_ℝ - a q.1) = 0 :=
      Finset.sum_eq_zero fun q hq => by rw [hEqRest q hq, sub_self, mul_zero]
    linarith
  have hq₀Eq : ⟪y, u q₀.1⟫_ℝ = a q₀.1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 hSingle).resolve_left hq₀)
  have hmem0 : q₀.1 ∈ g ⁻¹' {true} ∩ (S : Set (Fin n)) :=
    ⟨(hy q₀.1).2 ⟨hq₀W₀, hq₀Eq⟩, q₀.2⟩
  rw [hg] at hmem0
  exact hmem0.2 rfl

/-! ### Finite-domain VC uniform convergence bridge (`main.tex:953–969, 1388`) -/

/-- **Finite-domain VC uniform convergence**: under `t` independent uniform samples from a nonempty
`N : Finset (Fin n)`, if every finite subset of `Fin n` shattered by `G` has cardinality at most
`d` and `uniformConvergenceSampleSize d τ δ ≤ t`, then the fraction of samples on which some
`g ∈ G` deviates by at least `τ` from its true density on `N` is at most `δ`. -/
theorem prob_vc_uniform_deviation_le {n d t : ℕ} {N : Finset (Fin n)} (hN : N.Nonempty)
    {G : Cslib.MachineLearning.PACLearning.ConceptClass (Fin n) Bool}
    (hG : ∀ W : Finset (Fin n), Cslib.MachineLearning.PACLearning.SetShatters G ↑W → W.card ≤ d)
    {τ δ : ℝ} (hτ : 0 < τ) (hτ10 : τ ≤ 10) (hδ : 0 < δ)
    (ht : Cslib.MachineLearning.PACLearning.uniformConvergenceSampleSize d τ δ ≤ (t : ℝ))
    [hDec : DecidablePred fun ω : Fin t → {q : Fin n // q ∈ N} =>
      ∃ g ∈ G, τ ≤ |((Finset.univ.filter fun p : Fin t => g (ω p).1 = true).card : ℝ) / (t : ℝ) -
        ((N.filter fun q => g q = true).card : ℝ) / (N.card : ℝ)|] :
    ((Finset.univ.filter fun ω : Fin t → {q : Fin n // q ∈ N} =>
      ∃ g ∈ G, τ ≤ |((Finset.univ.filter fun p : Fin t => g (ω p).1 = true).card : ℝ) / (t : ℝ) -
        ((N.filter fun q => g q = true).card : ℝ) / (N.card : ℝ)|).card : ℝ) ≤
      δ * (Fintype.card (Fin t → {q : Fin n // q ∈ N}) : ℝ) := by
  classical
  obtain rfl : hDec = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let Dom := {q : Fin n // q ∈ N}
  have : Nonempty Dom := ⟨⟨hN.choose, hN.choose_spec⟩⟩
  let _ : MeasurableSpace Dom := ⊤
  have _ : MeasurableSingletonClass Dom := ⟨fun _ => trivial⟩
  let μ : Measure Dom := (Cslib.Probability.PMF.uniformOfFintype Dom).toMeasure
  have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let GDom : Cslib.MachineLearning.PACLearning.ConceptClass Dom Bool :=
    (fun g : Fin n → Bool => g ∘ Subtype.val) '' G
  have hGDom : ∀ W : Finset Dom,
      Cslib.MachineLearning.PACLearning.SetShatters GDom ↑W → W.card ≤ d := fun W hW =>
    Cslib.MachineLearning.PACLearning.SetShatters.card_le_of_comp hG hW
  have hVC := measure_pi_exists_le_abs_card_filter_div_sub_measure_le μ GDom t hτ.le
  have hSize :=
    four_mul_growthFunction_mul_exp_le_of_uniformConvergenceSampleSize_le hGDom hτ hτ10 hδ ht
  have hBound : Measure.pi (fun _ : Fin t => μ)
      {S : Fin t → Dom | ∃ g ∈ GDom,
        τ ≤ |((Finset.univ.filter fun p : Fin t => g (S p) = true).card : ℝ) / (t : ℝ) -
          (μ {z : Dom | g z = true}).toReal|} ≤ ENNReal.ofReal δ :=
    hVC.trans (ENNReal.ofReal_le_ofReal hSize)
  -- Identify `μ {z | g z.1 = true}` with `((N.filter (g · = true)).card : ℝ) / N.card`.
  have hμEq : ∀ g : Fin n → Bool,
      (μ {z : Dom | g z.1 = true}).toReal =
        ((N.filter fun q => g q = true).card : ℝ) / (N.card : ℝ) := by
    intro g
    have hm := Cslib.Probability.PMF.toMeasure_uniformOfFintype (α := Dom)
      (event := {z : Dom | g z.1 = true}) trivial
    change ((Cslib.Probability.PMF.uniformOfFintype Dom).toMeasure _).toReal = _
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv, Fintype.card_coe]
    congr 2
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.2 ⟨z.2, (Finset.mem_filter.1 hz).2⟩
    · intro z₁ _ z₂ _ h; exact Subtype.ext h
    · intro q hq
      obtain ⟨hqN, hqg⟩ := Finset.mem_filter.1 hq
      exact ⟨⟨q, hqN⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqg⟩, rfl⟩
  let E : Set (Fin t → Dom) := {ω : Fin t → Dom | ∃ g ∈ G,
    τ ≤ |((Finset.univ.filter fun p : Fin t => g (ω p).1 = true).card : ℝ) / (t : ℝ) -
      ((N.filter fun q => g q = true).card : ℝ) / (N.card : ℝ)|}
  have hEeq : E = {S : Fin t → Dom | ∃ g ∈ GDom,
      τ ≤ |((Finset.univ.filter fun p : Fin t => g (S p) = true).card : ℝ) / (t : ℝ) -
        (μ {z : Dom | g z = true}).toReal|} := by
    ext ω
    simp only [E, GDom, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨g, hg, hdev⟩
      exact ⟨g ∘ Subtype.val, ⟨g, hg, rfl⟩, by simpa [hμEq g] using hdev⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, hdev⟩
      exact ⟨g, hg, by simpa [hμEq g] using hdev⟩
  have hPiEq : Measure.pi (fun _ : Fin t => μ) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Dom)).toMeasure := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.toMeasure_pi]
  have hMeas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hCardE := Cslib.Probability.PMF.toMeasure_uniformOfFintype (α := Fin t → Dom) hMeas
  rw [← hEeq, hPiEq, hCardE] at hBound
  have hToReal :
      (((Finset.univ.filter fun ω : Fin t → Dom => ω ∈ E).card : ℝ) *
        ((Fintype.card (Fin t → Dom) : ℝ))⁻¹) ≤ δ := by
    have h1 := (ENNReal.le_ofReal_iff_toReal_le
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound) hδ.le).1 hBound
    simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] using h1
  have hCardPos : (0 : ℝ) < (Fintype.card (Fin t → Dom) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hMul := mul_le_mul_of_nonneg_right hToReal hCardPos.le
  rw [mul_assoc, inv_mul_cancel₀ hCardPos.ne', mul_one] at hMul
  convert hMul using 2
  congr 1
  ext ω
  simp [E]

/-- **Phase 1 Event (4) (`main.tex:953–969`)**: if `uniformConvergenceSampleSize (k + 1) τ δ ≤ t`,
then `t` uniform samples from layer `N` fail to satisfy `IsTauGoodLayer v N τ` with probability at
most `δ`. -/
theorem prob_not_isTauGoodLayer_le {n k t : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k))
    {N : Finset (Fin n)} (hN : N.Nonempty) {τ δ : ℝ} (hτ : 0 < τ) (hτ10 : τ ≤ 10) (hδ : 0 < δ)
    (ht : Cslib.MachineLearning.PACLearning.uniformConvergenceSampleSize (k + 1) τ δ ≤ (t : ℝ))
    [hDec : DecidablePred fun ω : Fin t → {q : Fin n // q ∈ N} =>
      IsTauGoodLayer v N τ (fun p => (ω p).1)] :
    ((Finset.univ.filter fun ω : Fin t → {q : Fin n // q ∈ N} =>
      ¬ IsTauGoodLayer v N τ (fun p => (ω p).1)).card : ℝ) ≤
      δ * (Fintype.card (Fin t → {q : Fin n // q ∈ N}) : ℝ) := by
  classical
  obtain rfl : hDec = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let G : Cslib.MachineLearning.PACLearning.ConceptClass (Fin n) Bool :=
    (fun g => g ∘ v) '' affineConceptClass k
  have hG : ∀ W : Finset (Fin n),
      Cslib.MachineLearning.PACLearning.SetShatters G ↑W → W.card ≤ k + 1 := fun W hW =>
    Cslib.MachineLearning.PACLearning.SetShatters.card_le_of_comp
      (fun V hV => vcDim_affineSubspaces_le V hV) hW
  have hsub : (Finset.univ.filter fun ω : Fin t → {q : Fin n // q ∈ N} =>
      ¬ IsTauGoodLayer v N τ (fun p => (ω p).1)) ⊆
      Finset.univ.filter fun ω : Fin t → {q : Fin n // q ∈ N} =>
        ∃ g ∈ G, τ ≤ |((Finset.univ.filter fun p : Fin t => g (ω p).1 = true).card : ℝ) / (t : ℝ) -
          ((N.filter fun q => g q = true).card : ℝ) / (N.card : ℝ)| := by
    intro ω hω
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hnot := (Finset.mem_filter.1 hω).2
    rw [isTauGoodLayer_iff] at hnot
    push Not at hnot
    obtain ⟨A, hA⟩ := hnot
    let gA : EuclideanSpace ℝ (Fin k) → Bool := fun x => decide (x ∈ A)
    refine ⟨gA ∘ v, ⟨gA, ⟨A, fun x => by simp [gA]⟩, rfl⟩, ?_⟩
    have h1 : ({q : Fin n | q ∈ N ∧ v q ∈ A} : Set (Fin n)).ncard =
        (N.filter fun q => (gA ∘ v) q = true).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [gA]
    have h2 : ({p : Fin t | v (ω p).1 ∈ A} : Set (Fin t)).ncard =
        (Finset.univ.filter fun p : Fin t => (gA ∘ v) (ω p).1 = true).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [gA]
    rw [h1, h2] at hA
    rw [abs_sub_comm]
    exact hA.le
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    (prob_vc_uniform_deviation_le hN hG hτ hτ10 hδ ht)

/-! ### Phase 1 Events (1), (2), (3) and Basis Change (`main.tex:931–988`) -/

/-- **Phase 1 Events (2) & (3) (`main.tex:938–951`)**: for any layer `j` of a `LayerSystem` and
sample count `t₀ ≥ k * g`, the fraction of `t₀`-tuples from `L.layer j` whose vectors together with
`L.subspace (j - 1)` (if `j > 0`) fail to span `L.subspace j` is at most `k * (1 - δ₀) ^ g`. -/
theorem prob_not_span_layer_le {n k ℓ g t₀ : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (hδ1 : δ₀ ≤ 1)
    (L : LayerSystem v δ₀ ℓ) (j : Fin ℓ) (ht₀ : k * g ≤ t₀)
    [hDec : DecidableRel (α := Submodule ℝ (EuclideanSpace ℝ (Fin k))) (· < ·)] :
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
      if hj : 0 < j.val then L.subspace ⟨j.val - 1, by omega⟩ else ⊥
    ((Finset.univ.filter fun ω : Fin t₀ → {q : Fin n // q ∈ L.layer j} =>
      S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1) < L.subspace j).card : ℝ) ≤
      (k : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin t₀ → {q : Fin n // q ∈ L.layer j}) : ℝ) := by
  classical
  obtain rfl : hDec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  intro S₀
  let Dom := {q : Fin n // q ∈ L.layer j}
  have hS₀le : S₀ ≤ L.subspace j := by
    dsimp only [S₀]
    split_ifs with hj
    · exact L.subspace_mono
        (show (⟨j.val - 1, by omega⟩ : Fin ℓ) ≤ j by change j.val - 1 ≤ j.val; omega)
    · exact bot_le
  have hStep : ∀ r : ℕ,
      ((Finset.univ.filter fun ω : Fin (r * g) → Dom =>
        Module.finrank ℝ ↥(S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1)) <
          min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + r)).card : ℝ) ≤
      (r : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin (r * g) → Dom) : ℝ) := by
    intro r
    induction r with
    | zero =>
      have hemp : (Finset.univ.filter fun ω : Fin (0 * g) → Dom =>
          Module.finrank ℝ ↥(S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1)) <
            min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + 0)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _
        have hle1 : Module.finrank ℝ S₀ ≤
            Module.finrank ℝ ↥(S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1)) :=
          Submodule.finrank_mono le_sup_left
        have hle2 : min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + 0) ≤
            Module.finrank ℝ S₀ := min_le_right _ _
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      simp
    | succ m ih =>
      -- Decompose `Fin ((m + 1) * g) → Dom` via `(Fin (m * g) → Dom) × (Fin g → Dom)`.
      let eIdx : Fin ((m + 1) * g) ≃ Fin (m * g) ⊕ Fin g :=
        (finCongr (by ring : (m + 1) * g = m * g + g)).trans finSumFinEquiv.symm
      let eFun : (Fin ((m + 1) * g) → Dom) ≃ (Fin (m * g) → Dom) × (Fin g → Dom) :=
        (Equiv.arrowCongr eIdx (Equiv.refl Dom)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
      let spanOf {m' : ℕ} (ω : Fin m' → Dom) : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
        S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1)
      have hSpanEq : ∀ ω : Fin ((m + 1) * g) → Dom,
          spanOf ω =
            spanOf (eFun ω).1 ⊔ Submodule.span ℝ (Set.range fun p => v ((eFun ω).2 p).1) := by
        intro ω
        dsimp only [spanOf]
        rw [sup_assoc]
        congr 1
        rw [← Submodule.span_union]
        congr 1
        ext x
        simp only [Set.mem_range, Set.mem_union, eFun, Equiv.trans_apply,
          Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
          Equiv.arrowCongr_apply]
        constructor
        · rintro ⟨p, rfl⟩
          cases h : eIdx p with
          | inl a =>
            refine Or.inl ⟨a, ?_⟩
            change v (ω (eIdx.symm (Sum.inl a))).1 = v (ω p).1
            rw [← h, Equiv.symm_apply_apply]
          | inr b =>
            refine Or.inr ⟨b, ?_⟩
            change v (ω (eIdx.symm (Sum.inr b))).1 = v (ω p).1
            rw [← h, Equiv.symm_apply_apply]
        · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
          · exact ⟨eIdx.symm (Sum.inl a), rfl⟩
          · exact ⟨eIdx.symm (Sum.inr b), rfl⟩
      let BadPrev : Finset (Fin (m * g) → Dom) := Finset.univ.filter fun ω₁ =>
        Module.finrank ℝ (spanOf ω₁) <
          min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + m)
      let BadPair : Finset ((Fin (m * g) → Dom) × (Fin g → Dom)) := Finset.univ.filter fun pr =>
        Module.finrank ℝ ↥(spanOf pr.1 ⊔ Submodule.span ℝ (Set.range fun p => v (pr.2 p).1)) <
          min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + (m + 1))
      have hCardEq : (Finset.univ.filter fun ω : Fin ((m + 1) * g) → Dom =>
          Module.finrank ℝ (spanOf ω) <
            min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + (m + 1))).card =
          BadPair.card := by
        refine Finset.card_bij (fun ω _ => eFun ω) ?_ ?_ ?_
        · intro ω hω
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [← hSpanEq ω]; exact (Finset.mem_filter.1 hω).2
        · intro _ _ _ _ h; exact eFun.injective h
        · intro pr hpr
          refine ⟨eFun.symm pr, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            eFun.apply_symm_apply pr⟩
          have := hSpanEq (eFun.symm pr)
          rw [eFun.apply_symm_apply] at this
          rw [this]; exact (Finset.mem_filter.1 hpr).2
      -- Every `pr ∈ BadPair` either has `pr.1 ∈ BadPrev`, or `spanOf pr.1 < L.subspace j` and
      -- every `p : Fin g` satisfies `v (pr.2 p).1 ∈ spanOf pr.1`.
      let BadStep : Finset ((Fin (m * g) → Dom) × (Fin g → Dom)) := Finset.univ.filter fun pr =>
        spanOf pr.1 < L.subspace j ∧ ∀ p : Fin g, v (pr.2 p).1 ∈ spanOf pr.1
      have hSubPair : BadPair ⊆ (BadPrev ×ˢ Finset.univ) ∪ BadStep := by
        intro pr hpr
        by_cases h1 : pr.1 ∈ BadPrev
        · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
          · have hle : spanOf pr.1 ≤ L.subspace j := sup_le hS₀le (Submodule.span_le.2
              fun _ ⟨p, hp⟩ => hp ▸ L.mem_subspace j (pr.1 p).1 (pr.1 p).2)
            have hlt : Module.finrank ℝ (spanOf pr.1) < Module.finrank ℝ (L.subspace j) := by
              have hA := (Finset.mem_filter.1 hpr).2
              have hmono : Module.finrank ℝ (spanOf pr.1) ≤
                  Module.finrank ℝ
                    ↥(spanOf pr.1 ⊔ Submodule.span ℝ (Set.range fun p => v (pr.2 p).1)) :=
                Submodule.finrank_mono le_sup_left
              have hmin : min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + (m + 1)) ≤
                  Module.finrank ℝ (L.subspace j) := min_le_left _ _
              omega
            exact lt_of_le_of_ne hle fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
          · intro p
            by_contra hnot
            have hstrict : spanOf pr.1 <
                spanOf pr.1 ⊔ Submodule.span ℝ (Set.range fun q => v (pr.2 q).1) :=
              lt_of_le_of_ne le_sup_left fun heq =>
                hnot (heq ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨p, rfl⟩))
            have hfr := Submodule.finrank_lt_finrank_of_lt hstrict
            have hA := (Finset.mem_filter.1 hpr).2
            have hNotB : ¬ Module.finrank ℝ (spanOf pr.1) <
                min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + m) :=
              fun h => h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            omega
      -- Bound `BadStep.card ≤ |Fin (m * g) → Dom| * ((1 - δ₀) ^ g * |Fin g → Dom|)`.
      have hStepCard : (BadStep.card : ℝ) ≤
          (1 - δ₀) ^ g * (Fintype.card (Fin ((m + 1) * g) → Dom) : ℝ) := by
        have hFiber : ∀ ω₁ : Fin (m * g) → Dom,
            ((Finset.univ.filter fun ω₂ : Fin g → Dom =>
              spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁).card : ℝ) ≤
            (1 - δ₀) ^ g * (Fintype.card (Fin g → Dom) : ℝ) := by
          intro ω₁
          by_cases hlt : spanOf ω₁ < L.subspace j
          · let InDom : Finset Dom := Finset.univ.filter fun q : Dom => v q.1 ∈ spanOf ω₁
            have hfull := L.full j (spanOf ω₁) hlt (fun hj => by
              have : S₀ = L.subspace ⟨j.val - 1, by omega⟩ := dite_eq_left hj
              exact this ▸ le_sup_left)
            have hInCard : (InDom.card : ℝ) ≤ (1 - δ₀) * (Fintype.card Dom : ℝ) := by
              have hbij : InDom.card = ((L.layer j).filter fun q => v q ∈ spanOf ω₁).card := by
                refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
                · intro q hq; exact Finset.mem_filter.2 ⟨q.2, (Finset.mem_filter.1 hq).2⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro q hq
                  obtain ⟨hqL, hqv⟩ := Finset.mem_filter.1 hq
                  exact ⟨⟨q, hqL⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqv⟩, rfl⟩
              have hEq : ({q : Fin n | q ∈ L.layer j ∧ v q ∈ spanOf ω₁} : Set (Fin n)).ncard =
                  InDom.card := by
                rw [hbij, ← Set.ncard_coe_finset]
                congr 1; ext q; simp
              rw [← hEq, Fintype.card_coe]
              exact hfull
            have hPiSub : (Finset.univ.filter fun ω₂ : Fin g → Dom =>
                spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁) ⊆
                Fintype.piFinset (fun _ : Fin g => InDom) := by
              intro ω₂ hω₂
              rw [Fintype.mem_piFinset]
              intro p
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hω₂).2.2 p⟩
            have hlePi : ((Finset.univ.filter fun ω₂ : Fin g → Dom =>
                spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁).card : ℝ) ≤
                (InDom.card : ℝ) ^ g := by
              have h1 := Finset.card_le_card hPiSub
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin] at h1
              exact_mod_cast h1
            calc _ ≤ (InDom.card : ℝ) ^ g := hlePi
              _ ≤ ((1 - δ₀) * (Fintype.card Dom : ℝ)) ^ g :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hInCard g
              _ = (1 - δ₀) ^ g * (Fintype.card (Fin g → Dom) : ℝ) := by
                  rw [mul_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          · have hemp : (Finset.univ.filter fun ω₂ : Fin g → Dom =>
                spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro _ _ h; exact hlt h.1
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            have h1 : 0 ≤ 1 - δ₀ := by linarith
            positivity
        have hBadEq : (BadStep.card : ℝ) = ∑ ω₁ : Fin (m * g) → Dom,
            ((Finset.univ.filter fun ω₂ : Fin g → Dom =>
              spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁).card : ℝ) := by
          have hNat : BadStep.card = ∑ ω₁ : Fin (m * g) → Dom,
              (Finset.univ.filter fun ω₂ : Fin g → Dom =>
                spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁).card := by
            simp only [BadStep, Finset.card_filter, Fintype.sum_prod_type]
          rw [hNat, Nat.cast_sum]
        rw [hBadEq]
        calc ∑ ω₁ : Fin (m * g) → Dom,
              ((Finset.univ.filter fun ω₂ : Fin g → Dom =>
                spanOf ω₁ < L.subspace j ∧ ∀ p : Fin g, v (ω₂ p).1 ∈ spanOf ω₁).card : ℝ)
            ≤ ∑ _ω₁ : Fin (m * g) → Dom, ((1 - δ₀) ^ g * (Fintype.card (Fin g → Dom) : ℝ)) :=
              Finset.sum_le_sum fun ω₁ _ => hFiber ω₁
          _ = (1 - δ₀) ^ g * ((Fintype.card (Fin (m * g) → Dom) : ℝ) *
                (Fintype.card (Fin g → Dom) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ = (1 - δ₀) ^ g * (Fintype.card (Fin ((m + 1) * g) → Dom) : ℝ) := by
              congr 1
              have hcard := Fintype.card_congr eFun
              rw [Fintype.card_prod] at hcard
              exact_mod_cast hcard.symm
      have hPrevLe : (BadPrev.card : ℝ) ≤
          (m : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin (m * g) → Dom) : ℝ) := ih
      have hPrevCard : (((BadPrev ×ˢ (Finset.univ : Finset (Fin g → Dom))).card : ℕ) : ℝ) ≤
          (m : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin ((m + 1) * g) → Dom) : ℝ) := by
        rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
        have hcard := Fintype.card_congr eFun
        rw [Fintype.card_prod] at hcard
        have hcardR : (Fintype.card (Fin ((m + 1) * g) → Dom) : ℝ) =
            (Fintype.card (Fin (m * g) → Dom) : ℝ) * (Fintype.card (Fin g → Dom) : ℝ) := by
          exact_mod_cast hcard
        rw [hcardR]
        calc (BadPrev.card : ℝ) * (Fintype.card (Fin g → Dom) : ℝ)
            ≤ ((m : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin (m * g) → Dom) : ℝ)) *
                (Fintype.card (Fin g → Dom) : ℝ) :=
              mul_le_mul_of_nonneg_right hPrevLe (Nat.cast_nonneg _)
          _ = _ := by ring
      have hUnionNat : BadPair.card ≤
          (BadPrev ×ˢ (Finset.univ : Finset (Fin g → Dom))).card + BadStep.card :=
        (Finset.card_le_card hSubPair).trans (Finset.card_union_le _ _)
      have hUnion : (BadPair.card : ℝ) ≤
          (((BadPrev ×ˢ (Finset.univ : Finset (Fin g → Dom))).card : ℕ) : ℝ) +
            (BadStep.card : ℝ) := by
        exact_mod_cast hUnionNat
      rw [hCardEq, Nat.cast_succ]
      linarith
  -- Specialize `hStep` to `r = k` and restrict `Fin t₀` to `Fin (k * g)`.
  have hkBound := hStep k
  have hMinEq : min (Module.finrank ℝ (L.subspace j)) (Module.finrank ℝ S₀ + k) =
      Module.finrank ℝ (L.subspace j) := by
    apply min_eq_left
    have hle : Module.finrank ℝ (L.subspace j) ≤ k := by
      have := Submodule.finrank_le (L.subspace j)
      simpa [finrank_euclideanSpace_fin] using this
    omega
  rw [hMinEq] at hkBound
  -- Project `Fin t₀ → Dom` onto `(Fin (k * g) → Dom) × (Fin (t₀ - k * g) → Dom)`.
  let eSplit : Fin t₀ ≃ Fin (k * g) ⊕ Fin (t₀ - k * g) :=
    (finCongr (by omega : t₀ = k * g + (t₀ - k * g))).trans finSumFinEquiv.symm
  let eAll : (Fin t₀ → Dom) ≃ (Fin (k * g) → Dom) × (Fin (t₀ - k * g) → Dom) :=
    (Equiv.arrowCongr eSplit (Equiv.refl Dom)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let BadKG : Finset (Fin (k * g) → Dom) := Finset.univ.filter fun ω₁ =>
    Module.finrank ℝ ↥(S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω₁ p).1)) <
      Module.finrank ℝ (L.subspace j)
  have hLeCard : (Finset.univ.filter fun ω : Fin t₀ → Dom =>
      S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1) < L.subspace j).card ≤
      (BadKG ×ˢ (Finset.univ : Finset (Fin (t₀ - k * g) → Dom))).card := by
    refine Finset.card_le_card_of_injOn eAll ?_ (fun _ _ _ _ h => eAll.injective h)
    intro ω hω
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hlt := (Finset.mem_filter.1 hω).2
    have hsub : S₀ ⊔ Submodule.span ℝ (Set.range fun p => v ((eAll ω).1 p).1) ≤
        S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1) := by
      refine sup_le le_sup_left (le_trans (Submodule.span_mono ?_) le_sup_right)
      rintro _ ⟨p, rfl⟩
      exact ⟨eSplit.symm (Sum.inl p), rfl⟩
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hsub hlt)
  have hCardAll : (Fintype.card (Fin t₀ → Dom) : ℝ) =
      (Fintype.card (Fin (k * g) → Dom) : ℝ) * (Fintype.card (Fin (t₀ - k * g) → Dom) : ℝ) := by
    have := Fintype.card_congr eAll
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  calc ((Finset.univ.filter fun ω : Fin t₀ → Dom =>
          S₀ ⊔ Submodule.span ℝ (Set.range fun p => v (ω p).1) < L.subspace j).card : ℝ)
      ≤ ((BadKG ×ˢ (Finset.univ : Finset (Fin (t₀ - k * g) → Dom))).card : ℝ) :=
        Nat.cast_le.2 hLeCard
    _ = (BadKG.card : ℝ) * (Fintype.card (Fin (t₀ - k * g) → Dom) : ℝ) := by
        rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
    _ ≤ ((k : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin (k * g) → Dom) : ℝ)) *
          (Fintype.card (Fin (t₀ - k * g) → Dom) : ℝ) :=
        mul_le_mul_of_nonneg_right hkBound (Nat.cast_nonneg _)
    _ = (k : ℝ) * (1 - δ₀) ^ g * (Fintype.card (Fin t₀ → Dom) : ℝ) := by
        rw [hCardAll]; ring

/-- **Phase 1 Event (1) (`main.tex:931–936`)**: for a clean block `I × J` with
`submatrixL0Error A I J u w < ε₁ * |I| * |J|`, a uniform pair of `t₀`-samples `(r, s)` from `I`
and `J` contains a disagreeing entry `(r p, s q)` with probability at most `t₀² * ε₁`. -/
theorem prob_clean_block_sample_error_le {nR nC k t₀ : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (I : Finset (Fin nR)) (J : Finset (Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) {ε₁ : ℝ}
    (hclean : (submatrixL0Error A I J u w : ℝ) ≤ ε₁ * (I.card : ℝ) * (J.card : ℝ))
    [hDec : DecidableEq ℝ] :
    let DomR := {i : Fin nR // i ∈ I}
    let DomC := {j : Fin nC // j ∈ J}
    ((Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
      ∃ p q : Fin t₀,
        dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1).card : ℝ) ≤
      (t₀ : ℝ) ^ 2 * ε₁ * (Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) : ℝ) := by
  classical
  obtain rfl : hDec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  intro DomR DomC
  rcases Nat.eq_zero_or_pos t₀ with rfl | ht₀pos
  · have hemp : (Finset.univ.filter fun pr : (Fin 0 → DomR) × (Fin 0 → DomC) =>
        ∃ p q : Fin 0, dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro _ _ ⟨p, _⟩; exact Fin.elim0 p
    rw [hemp, Finset.card_empty, Nat.cast_zero]; simp
  -- Union bound over all `(p, q) ∈ Fin t₀ × Fin t₀`.
  have hPair : ∀ p q : Fin t₀,
      ((Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
        dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1).card : ℝ) ≤
      ε₁ * (Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) : ℝ) := by
    intro p q
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · have h0 : Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) = 0 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        have : Fintype.card DomR = 0 := by simp [DomR]
        rw [this, zero_pow ht₀pos.ne', zero_mul]
      have hemp : (Finset.univ : Finset ((Fin t₀ → DomR) × (Fin t₀ → DomC))) = ∅ :=
        Finset.card_eq_zero.1 (by simpa using h0)
      simp [hemp, h0]
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · have h0 : Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) = 0 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_fin]
        have : Fintype.card DomC = 0 := by simp [DomC]
        rw [this, zero_pow ht₀pos.ne', mul_zero]
      have hemp : (Finset.univ : Finset ((Fin t₀ → DomR) × (Fin t₀ → DomC))) = ∅ :=
        Finset.card_eq_zero.1 (by simpa using h0)
      simp [hemp, h0]
    -- Re-index by evaluating `(pr.1 p, pr.2 q)` and forgetting coordinates `p, q`.
    let RRest := {r : Fin t₀ // r ≠ p} → DomR
    let CRest := {c : Fin t₀ // c ≠ q} → DomC
    let eR : (Fin t₀ → DomR) ≃ DomR × RRest :=
      (Equiv.piEquivPiSubtypeProd (fun r : Fin t₀ => r = p) (fun _ => DomR)).trans
        (Equiv.prodCongr (Equiv.piUnique (fun _ : {r : Fin t₀ // r = p} => DomR)) (Equiv.refl _))
    let eC : (Fin t₀ → DomC) ≃ DomC × CRest :=
      (Equiv.piEquivPiSubtypeProd (fun c : Fin t₀ => c = q) (fun _ => DomC)).trans
        (Equiv.prodCongr (Equiv.piUnique (fun _ : {c : Fin t₀ // c = q} => DomC)) (Equiv.refl _))
    let BadRC : Finset (DomR × DomC) := Finset.univ.filter fun xy =>
      dotProduct (u xy.1.1) (w xy.2.1) ≠ A xy.1.1 xy.2.1
    have hBadRC : BadRC.card = submatrixL0Error A I J u w := by
      rw [submatrixL0Error_eq_card_filter]
      refine Finset.card_bij (fun xy _ => (xy.1.1, xy.2.1)) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨xy.1.2, xy.2.2⟩,
          (Finset.mem_filter.1 hxy).2⟩
      · intro xy₁ _ xy₂ _ h
        exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
      · intro ij hij
        obtain ⟨hijP, hne⟩ := Finset.mem_filter.1 hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.1 hijP
        exact ⟨(⟨ij.1, hi⟩, ⟨ij.2, hj⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩
    let eFull : ((Fin t₀ → DomR) × (Fin t₀ → DomC)) ≃ (DomR × DomC) × (RRest × CRest) :=
      (Equiv.prodCongr eR eC).trans (Equiv.prodProdProdComm _ _ _ _)
    have hEval : ∀ pr : (Fin t₀ → DomR) × (Fin t₀ → DomC),
        (eFull pr).1 = (pr.1 p, pr.2 q) := fun pr => rfl
    have hCard : (Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
        dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1).card =
        BadRC.card * Fintype.card (RRest × CRest) := by
      rw [← Finset.card_univ (α := RRest × CRest), ← Finset.card_product]
      refine Finset.card_bij (fun pr _ => eFull pr) ?_ (fun _ _ _ _ h => eFull.injective h) ?_
      · intro pr hpr
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [hEval pr]; exact (Finset.mem_filter.1 hpr).2
      · intro z hz
        refine ⟨eFull.symm z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eFull.apply_symm_apply z⟩
        have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hz).1).2
        have h2 := hEval (eFull.symm z)
        rw [eFull.apply_symm_apply] at h2
        have h2a : (eFull.symm z).1 p = z.1.1 := (congrArg Prod.fst h2).symm
        have h2b : (eFull.symm z).2 q = z.1.2 := (congrArg Prod.snd h2).symm
        rw [h2a, h2b]
        exact h1
    have hTot : (Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) : ℝ) =
        (I.card : ℝ) * (J.card : ℝ) * (Fintype.card (RRest × CRest) : ℝ) := by
      have h1 := Fintype.card_congr eFull
      rw [Fintype.card_prod (α := DomR × DomC), Fintype.card_prod (α := DomR)] at h1
      simp only [DomR, DomC, Fintype.card_coe] at h1
      exact_mod_cast h1
    rw [hCard, hBadRC, Nat.cast_mul, hTot]
    calc (submatrixL0Error A I J u w : ℝ) * (Fintype.card (RRest × CRest) : ℝ)
        ≤ (ε₁ * (I.card : ℝ) * (J.card : ℝ)) * (Fintype.card (RRest × CRest) : ℝ) :=
          mul_le_mul_of_nonneg_right hclean (Nat.cast_nonneg _)
      _ = ε₁ * ((I.card : ℝ) * (J.card : ℝ) * (Fintype.card (RRest × CRest) : ℝ)) := by ring
  have hSub : (Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
      ∃ p q : Fin t₀, dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1) ⊆
      (Finset.univ : Finset (Fin t₀ × Fin t₀)).biUnion fun pq =>
        Finset.univ.filter fun pr =>
          dotProduct (u (pr.1 pq.1).1) (w (pr.2 pq.2).1) ≠ A (pr.1 pq.1).1 (pr.2 pq.2).1 := by
    intro pr hpr
    obtain ⟨p, q, hne⟩ := (Finset.mem_filter.1 hpr).2
    exact Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
  calc ((Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
          ∃ p q : Fin t₀,
            dotProduct (u (pr.1 p).1) (w (pr.2 q).1) ≠ A (pr.1 p).1 (pr.2 q).1).card : ℝ)
      ≤ ∑ pq : Fin t₀ × Fin t₀,
          ((Finset.univ.filter fun pr : (Fin t₀ → DomR) × (Fin t₀ → DomC) =>
            dotProduct (u (pr.1 pq.1).1) (w (pr.2 pq.2).1) ≠
              A (pr.1 pq.1).1 (pr.2 pq.2).1).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑ _pq : Fin t₀ × Fin t₀,
          (ε₁ * (Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) : ℝ)) :=
        Finset.sum_le_sum fun pq _ => hPair pq.1 pq.2
    _ = (t₀ : ℝ) ^ 2 * ε₁ * (Fintype.card ((Fin t₀ → DomR) × (Fin t₀ → DomC)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Phase 1 invertible change of basis (`main.tex:979–981`)**: given any `k` linearly independent
row vectors `b : Fin k → Fin k → ℝ`, there exists an invertible matrix `C ∈ GL_k(ℝ)` such that
`U' = U * C` and `W' = W * (C⁻¹)ᵀ` satisfy `U' * W'ᵀ = U * Wᵀ` and the `i`-th transformed basis
vector `(Cᵀ *ᵥ b i)` equals the `i`-th standard basis vector `Pi.single i 1`. -/
theorem exists_basis_change_eq_std {nR nC k : ℕ}
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ)
    (b : Fin k → Fin k → ℝ) (hb : LinearIndependent ℝ b) :
    ∃ (C : Matrix (Fin k) (Fin k) ℝ),
      IsUnit C.det ∧
      (U * C) * (W * C⁻¹ᵀ)ᵀ = U * Wᵀ ∧
      ∀ i : Fin k, Cᵀ.mulVec (b i) = Pi.single i 1 := by
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of b
  have hBdet : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.linearIndependent_row_iff_isUnit (A := B)).1 hb
  let C : Matrix (Fin k) (Fin k) ℝ := B⁻¹
  have hCdet : IsUnit C.det := by
    have hmul : B * C = 1 := Matrix.mul_nonsing_inv B hBdet
    have hdmul : B.det * C.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact ⟨⟨C.det, B.det, by rw [mul_comm]; exact hdmul, hdmul⟩, rfl⟩
  refine ⟨C, hCdet, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc U C,
      ← Matrix.mul_assoc C C⁻¹ Wᵀ, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
  · intro i
    ext j
    have hBC : B * C = 1 := Matrix.mul_nonsing_inv B hBdet
    have hij := congrFun (congrFun hBC i) j
    simpa [B, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, dotProduct,
      mul_comm, eq_comm] using hij

end Papers.arxiv_2311_00892
