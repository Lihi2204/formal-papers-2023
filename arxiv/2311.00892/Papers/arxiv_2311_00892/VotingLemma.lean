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

public import Papers.arxiv_2311_00892.VotingCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Voting Lemma — Second Claim and Combined Statement (`lem:min`, `main.tex` §4.2 & §4.5)

Completes the formalization of Lemma `lem:min` (`main.tex:1071–1088, 1372–1473`), proving the
conditional expected error bound (`voting_expected_error_le`) and assembling the full combined
statement (`voting_lemma`).

## Main results

* `voting_expected_error_le`: Second Claim of Lemma `lem:min` (`main.tex:1086, 1372–1472`).
* `voting_lemma`: combined statement of Lemma `lem:min` with explicit polynomial sample bound
  (`main.tex:1071–1088`).
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Cslib.MachineLearning.PACLearning
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Second Claim of Lemma `lem:min` (`main.tex:1086, 1372–1472`) -/

/-- Exact layer-wise empirical vs. true error deviation from the disjoint decomposition
`{q ∈ N_i | ⟪y, u q⟫ = a q} = (N_y \ (N_y ∩ W_i)) ∪ W_{i, y}` (`main.tex:1382–1386`). -/
private theorem abs_betaLayer_sub_gammaLayer_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ u₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (a : Fin n → ℝ) (xStar y : EuclideanSpace ℝ (Fin k)) (ht : 0 < t)
    {ω : VotingSample L t} (hgood : AllTauGood L τ t ω) (i : Fin ℓ)
    [hDec : DecidableEq ℝ]
    (hW1 : |gammaSet L t ω i ((L.layer i).filter fun q =>
        q ∈ (L.layer i).filter (fun q' => ⟪xStar, u q'⟫_ℝ ≠ a q') ∧ ⟪y, u q⟫_ℝ = a q) -
      (((L.layer i).filter fun q =>
        q ∈ (L.layer i).filter (fun q' => ⟪xStar, u q'⟫_ℝ ≠ a q') ∧ ⟪y, u q⟫_ℝ = a q).card : ℝ)| ≤
      u₀ * ((L.layer i).card : ℝ))
    (hW2 : |gammaSet L t ω i ((L.layer i).filter fun q =>
        q ∈ (L.layer i).filter (fun q' => ⟪xStar, u q'⟫_ℝ ≠ a q') ∧ ⟪y - xStar, u q⟫_ℝ = 0) -
      (((L.layer i).filter fun q =>
        q ∈ (L.layer i).filter (fun q' => ⟪xStar, u q'⟫_ℝ ≠ a q') ∧
          ⟪y - xStar, u q⟫_ℝ = 0).card : ℝ)| ≤
      u₀ * ((L.layer i).card : ℝ)) :
    |(betaLayer L a y i : ℝ) - gammaLayer L a t ω y i| ≤
      (τ + 2 * u₀) * ((L.layer i).card : ℝ) := by
  classical
  obtain rfl : hDec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have hNiPos : (0 : ℝ) < ((L.layer i).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty i))
  let W_i : Finset (Fin n) := (L.layer i).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
  let G_y : Finset (Fin n) := (L.layer i).filter fun q => ⟪y, u q⟫_ℝ = a q
  let N_y : Finset (Fin n) := (L.layer i).filter fun q => ⟪y - xStar, u q⟫_ℝ = 0
  let NW_y : Finset (Fin n) := (L.layer i).filter fun q => q ∈ W_i ∧ ⟪y - xStar, u q⟫_ℝ = 0
  let W_iy : Finset (Fin n) := (L.layer i).filter fun q => q ∈ W_i ∧ ⟪y, u q⟫_ℝ = a q
  -- Pointwise indicator identity on `L.layer i`: `1_{G_y} + 1_{NW_y} = 1_{N_y} + 1_{W_iy}`.
  have hInd : ∀ q ∈ L.layer i,
      (if q ∈ G_y then (1 : ℝ) else 0) + (if q ∈ NW_y then 1 else 0) =
      (if q ∈ N_y then 1 else 0) + (if q ∈ W_iy then 1 else 0) := by
    intro q hq
    have hSub0 : ⟪y - xStar, u q⟫_ℝ = 0 ↔ ⟪y, u q⟫_ℝ = ⟪xStar, u q⟫_ℝ := by
      rw [inner_sub_left, sub_eq_zero]
    by_cases hW : ⟪xStar, u q⟫_ℝ = a q
    · have hnotW : q ∉ W_i := by simp [W_i, hW]
      have hnotNW : q ∉ NW_y := by simp [NW_y, hnotW]
      have hnotWiy : q ∉ W_iy := by simp [W_iy, hnotW]
      have hiff : q ∈ G_y ↔ q ∈ N_y := by
        simp [G_y, N_y, hq, hSub0, hW]
      simp [hnotNW, hnotWiy, hiff]
    · have hinW : q ∈ W_i := Finset.mem_filter.2 ⟨hq, hW⟩
      have hiff1 : q ∈ G_y ↔ q ∈ W_iy := by simp [G_y, W_iy, hq, hinW]
      have hiff2 : q ∈ NW_y ↔ q ∈ N_y := by simp [NW_y, N_y, hq, hinW]
      simp [hiff1, hiff2, add_comm]
  have hCardId : (G_y.card : ℝ) + (NW_y.card : ℝ) = (N_y.card : ℝ) + (W_iy.card : ℝ) := by
    have hsum := Finset.sum_congr rfl fun q hq => hInd q hq
    simp_rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
    have hEqF : ∀ S : Finset (Fin n), S ⊆ L.layer i →
        ((L.layer i).filter fun q => q ∈ S).card = S.card := fun S hS => by
      congr 1; ext q; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [hEqF G_y (Finset.filter_subset _ _), hEqF NW_y (Finset.filter_subset _ _),
      hEqF N_y (Finset.filter_subset _ _), hEqF W_iy (Finset.filter_subset _ _)] at hsum
    exact hsum
  have hGamId : gammaSet L t ω i G_y + gammaSet L t ω i NW_y =
      gammaSet L t ω i N_y + gammaSet L t ω i W_iy := by
    have hsum : ∑ p : Fin t,
        ((if (ω i p).1 ∈ G_y then (1 : ℝ) else 0) + (if (ω i p).1 ∈ NW_y then 1 else 0)) =
        ∑ p : Fin t,
        ((if (ω i p).1 ∈ N_y then (1 : ℝ) else 0) + (if (ω i p).1 ∈ W_iy then 1 else 0)) :=
      Finset.sum_congr rfl fun p _ => hInd (ω i p).1 (ω i p).2
    simp_rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
    have hmul := congrArg (fun z : ℝ => z * (((L.layer i).card : ℝ) / (t : ℝ))) hsum
    simp only [add_mul] at hmul
    simpa only [gammaSet_eq, mul_div_assoc] using hmul
  -- `β_i(y) = n_i - |G_y|` and `γ_i(y) = n_i - γ_i(G_y)`.
  have hBetaEq : (betaLayer L a y i : ℝ) = ((L.layer i).card : ℝ) - (G_y.card : ℝ) := by
    have h1 : betaLayer L a y i + G_y.card = (L.layer i).card := by
      rw [betaLayer_eq_card_filter]
      have hdisj : Disjoint ((L.layer i).filter fun q => ⟪y, u q⟫_ℝ ≠ a q) G_y := by
        rw [Finset.disjoint_left]; intro q hq1 hq2
        exact (Finset.mem_filter.1 hq1).2 (Finset.mem_filter.1 hq2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext q; simp only [G_y, Finset.mem_union, Finset.mem_filter]; tauto
    have h1R : (betaLayer L a y i : ℝ) + (G_y.card : ℝ) = ((L.layer i).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hGamEq : gammaLayer L a t ω y i = ((L.layer i).card : ℝ) - gammaSet L t ω i G_y := by
    have h1 : (Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ ≠ a (ω i p).1).card +
        (Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ G_y).card = t := by
      have hGeq : (Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ G_y) =
          Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ = a (ω i p).1 := by
        ext p; simp [G_y]
      rw [hGeq]
      have hdisj : Disjoint
          (Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ ≠ a (ω i p).1)
          (Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ = a (ω i p).1) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ ≠ a (ω i p).1) ∪
          (Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ = a (ω i p).1) =
          Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have h1R : ((Finset.univ.filter fun p : Fin t => ⟪y, u (ω i p).1⟫_ℝ ≠ a (ω i p).1).card : ℝ) +
        ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ G_y).card : ℝ) = (t : ℝ) := by
      exact_mod_cast h1
    simp only [gammaLayer_eq, gammaSet_eq]
    field_simp
    linarith
  -- Bound `|γ_i(N_y) - |N_y|| ≤ τ * n_i` using `AllTauGood` on `(ℝ ∙ (y - xStar))ᗮ`.
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℝ ({y - xStar} : Set _))ᗮ
  have hTauNy : |gammaSet L t ω i N_y - (N_y.card : ℝ)| ≤ τ * ((L.layer i).card : ℝ) := by
    have hT := (isTauGoodLayer_iff.1 (allTauGood_iff.1 hgood i)) H.toAffineSubspace
    have hMemH : ∀ q : Fin n, u q ∈ H.toAffineSubspace ↔ ⟪y - xStar, u q⟫_ℝ = 0 := by
      intro q
      simp only [Submodule.mem_toAffineSubspace, H, Submodule.mem_orthogonal']
      constructor
      · intro h
        have := h (y - xStar) (Submodule.subset_span rfl)
        rwa [real_inner_comm] at this
      · intro h z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [real_inner_smul_right, real_inner_comm, h, mul_zero]
    have hS1 : ({q : Fin n | q ∈ L.layer i ∧ u q ∈ H.toAffineSubspace} : Set (Fin n)).ncard =
        N_y.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [N_y, hMemH]
    have hS2 : ({p : Fin t | u (ω i p).1 ∈ H.toAffineSubspace} : Set (Fin t)).ncard =
        (Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ N_y).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [N_y, hMemH]
    rw [hS1, hS2] at hT
    have habs : |((N_y.card : ℝ) / ((L.layer i).card : ℝ) -
          ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ N_y).card : ℝ) / (t : ℝ)) *
          ((L.layer i).card : ℝ)| ≤ τ * ((L.layer i).card : ℝ) := by
      rw [abs_mul, abs_of_pos hNiPos]
      exact mul_le_mul_of_nonneg_right hT hNiPos.le
    have hEqArg : ((N_y.card : ℝ) / ((L.layer i).card : ℝ) -
          ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ N_y).card : ℝ) / (t : ℝ)) *
          ((L.layer i).card : ℝ) = (N_y.card : ℝ) - gammaSet L t ω i N_y := by
      rw [sub_mul, div_mul_cancel₀ _ hNiPos.ne', gammaSet_eq]; ring
    rw [hEqArg, abs_sub_comm] at habs
    exact habs
  have hDiff : (betaLayer L a y i : ℝ) - gammaLayer L a t ω y i =
      (gammaSet L t ω i N_y - (N_y.card : ℝ)) -
        (gammaSet L t ω i NW_y - (NW_y.card : ℝ)) +
        (gammaSet L t ω i W_iy - (W_iy.card : ℝ)) := by
    linarith
  rw [hDiff]
  have hTri1 := abs_add_le
    ((gammaSet L t ω i N_y - (N_y.card : ℝ)) - (gammaSet L t ω i NW_y - (NW_y.card : ℝ)))
    (gammaSet L t ω i W_iy - (W_iy.card : ℝ))
  have hTri2 := abs_sub
    (gammaSet L t ω i N_y - (N_y.card : ℝ)) (gammaSet L t ω i NW_y - (NW_y.card : ℝ))
  linarith

/-- Trivial bound `|γ_i(E) - |E|| ≤ n_i` for any `E ⊆ L.layer i`. -/
private theorem abs_gammaSet_sub_card_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (ht : 0 < t) (ω : VotingSample L t) (i : Fin ℓ) (E : Finset (Fin n)) (hE : E ⊆ L.layer i) :
    |gammaSet L t ω i E - (E.card : ℝ)| ≤ ((L.layer i).card : ℝ) := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have h1 : 0 ≤ gammaSet L t ω i E := by simp only [gammaSet_eq]; positivity
  have h2 : gammaSet L t ω i E ≤ ((L.layer i).card : ℝ) := by
    simp only [gammaSet_eq]
    rw [div_le_iff₀ htpos]
    have hc : ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ E).card : ℝ) ≤ (t : ℝ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun p => (ω i p).1 ∈ E)
      simpa [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℝ).2 this)
    nlinarith [Nat.cast_nonneg (α := ℝ) (L.layer i).card]
  have h3 : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
  have h4 : (E.card : ℝ) ≤ ((L.layer i).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hE)
  rw [abs_le]
  constructor <;> linarith

/-- Union bound for the VC bad event across all `ℓ` layers with opaque parameters `u₀, δVC`. -/
private theorem badVC_card_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ u₀ δVC : ℝ} (L : LayerSystem u δ₀ ℓ)
    (a : Fin n → ℝ) (W : Fin ℓ → Finset (Fin n))
    (hu₀pos : 0 < u₀) (hu₀10 : u₀ ≤ 10) (hδVCpos : 0 < δVC)
    (htVC : uniformConvergenceSampleSize (k + 1) u₀ δVC ≤ (t : ℝ))
    [DecidablePred fun ω : VotingSample L t =>
      ∃ i : Fin ℓ,
        (∃ g ∈ hyperplaneConceptClass u a (W i), u₀ ≤
          |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)|) ∨
        (∃ g ∈ hyperplaneConceptClass u (fun _ => 0) (W i), u₀ ≤
          |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)|)] :
    ((Finset.univ.filter fun ω : VotingSample L t =>
      ∃ i : Fin ℓ,
        (∃ g ∈ hyperplaneConceptClass u a (W i), u₀ ≤
          |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)|) ∨
        (∃ g ∈ hyperplaneConceptClass u (fun _ => 0) (W i), u₀ ≤
          |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q =
              true).card : ℝ) / ((L.layer i).card : ℝ)|)).card : ℝ) ≤
      (2 * (ℓ : ℝ) * δVC) * (Fintype.card (VotingSample L t) : ℝ) := by
  classical
  let BadAt (i : Fin ℓ) (G : ConceptClass (Fin n) Bool)
      (s : Fin t → {q : Fin n // q ∈ L.layer i}) : Prop :=
    ∃ g ∈ G, u₀ ≤ |((Finset.univ.filter fun p : Fin t => g (s p).1 = true).card : ℝ) / (t : ℝ) -
      (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)|
  let B1 (i : Fin ℓ) : Finset (VotingSample L t) :=
    Finset.univ.filter fun ω => BadAt i (hyperplaneConceptClass u a (W i)) (ω i)
  let B2 (i : Fin ℓ) : Finset (VotingSample L t) :=
    Finset.univ.filter fun ω => BadAt i (hyperplaneConceptClass u (fun _ => 0) (W i)) (ω i)
  have hSub : (Finset.univ.filter fun ω : VotingSample L t =>
      ∃ i : Fin ℓ, BadAt i (hyperplaneConceptClass u a (W i)) (ω i) ∨
        BadAt i (hyperplaneConceptClass u (fun _ => 0) (W i)) (ω i)) ⊆
      (Finset.univ : Finset (Fin ℓ)).biUnion fun i => B1 i ∪ B2 i := by
    intro ω hω
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hω).2
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
    rcases hi with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
  have hEach : ∀ i : Fin ℓ,
      ((B1 i ∪ B2 i).card : ℝ) ≤ (2 * δVC) * (Fintype.card (VotingSample L t) : ℝ) := by
    intro i
    have hVC1 := prob_vc_uniform_deviation_le (t := t) (L.nonempty i)
      (fun S hS => vcDim_hyperplanes_le u a (W i) S hS) hu₀pos hu₀10 hδVCpos htVC
    have hVC2 := prob_vc_uniform_deviation_le (t := t) (L.nonempty i)
      (fun S hS => vcDim_hyperplanes_le u (fun _ => 0) (W i) S hS) hu₀pos hu₀10 hδVCpos htVC
    have h1 : ((B1 i).card : ℝ) ≤ δVC * (Fintype.card (VotingSample L t) : ℝ) := by
      have hlift := card_filter_votingSample_eval_le L i
        (BadAt i (hyperplaneConceptClass u a (W i))) (δ := δVC)
        (by
          refine (le_of_eq ?_).trans hVC1
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext s; simp [BadAt])))
      refine (le_of_eq ?_).trans hlift
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext ω; simp [B1]))
    have h2 : ((B2 i).card : ℝ) ≤ δVC * (Fintype.card (VotingSample L t) : ℝ) := by
      have hlift := card_filter_votingSample_eval_le L i
        (BadAt i (hyperplaneConceptClass u (fun _ => 0) (W i))) (δ := δVC)
        (by
          refine (le_of_eq ?_).trans hVC2
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext s; simp [BadAt])))
      refine (le_of_eq ?_).trans hlift
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext ω; simp [B2]))
    have hu : ((B1 i ∪ B2 i).card : ℝ) ≤ ((B1 i).card : ℝ) + ((B2 i).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (B1 i) (B2 i)
    linarith only [h1, h2, hu]
  have hUnion : ((Finset.univ.filter fun ω : VotingSample L t =>
      ∃ i : Fin ℓ, BadAt i (hyperplaneConceptClass u a (W i)) (ω i) ∨
        BadAt i (hyperplaneConceptClass u (fun _ => 0) (W i)) (ω i)).card : ℝ) ≤
      ∑ i : Fin ℓ, ((B1 i ∪ B2 i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hRes : ((Finset.univ.filter fun ω : VotingSample L t =>
      ∃ i : Fin ℓ, BadAt i (hyperplaneConceptClass u a (W i)) (ω i) ∨
        BadAt i (hyperplaneConceptClass u (fun _ => 0) (W i)) (ω i)).card : ℝ) ≤
      (2 * (ℓ : ℝ) * δVC) * (Fintype.card (VotingSample L t) : ℝ) := by
    calc _ ≤ ∑ _i : Fin ℓ, ((2 * δVC) * (Fintype.card (VotingSample L t) : ℝ)) :=
          hUnion.trans (Finset.sum_le_sum fun i _ => hEach i)
      _ = (2 * (ℓ : ℝ) * δVC) * (Fintype.card (VotingSample L t) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  convert hRes using 2

private theorem voting_method2_alg (x y z w e g : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    ((35 * x / (y * z)) * (e * y / (4800 * w)) * (2 * g)) * (2 * z) =
      (140 / 4800) * (e / w) * x * g := by
  field_simp; ring

/-- Per-layer Method 2 tail bound for `voting_expected_error_le`, with opaque `ε₀`. -/
private theorem voting_method2_layer_bound {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ ε₀ : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k))
    (hδ₀ : 0 < δ₀) (hτ : τ < δ₀ / 100) (hε₀pos : 0 < ε₀)
    (htpos : 0 < t) (hT1 : 1 ≤ 0.1 * δ₀ * (t : ℝ))
    (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    (choose : VotingSample L t → EuclideanSpace ℝ (Fin k))
    (hchoose : ∀ ω, IsVotingMinimizer L hℓ a t ω (choose ω))
    [DecidablePred (AllTauGood L τ t)]
    (hGoodProb : (Fintype.card (VotingSample L t) : ℝ) / 2 ≤
      ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ))
    (hExpBound : Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) ≤ ε₀ * δ₀ / (4800 * (ℓ : ℝ)))
    (f : Fin ℓ) (hSmall : (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer f).card : ℝ))
    [DecidablePred fun ω : VotingSample L t =>
      (∃ v ∈ L.subspace f, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
        ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0] :
    let Good := Finset.univ.filter (AllTauGood L τ t)
    let IsFirst (r : Fin ℓ) (ω : VotingSample L t) : Prop :=
      (∃ v ∈ L.subspace r, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
        ∀ i : Fin ℓ, i < r → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
    ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ)) ≤
      (ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
  classical
  intro Good IsFirst
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
  let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
  let EvA : Finset (VotingSample L t) := Finset.univ.filter fun ω =>
    0.1 * δ₀ * ((L.layer f).card : ℝ) < gammaSet L t ω f (W f)
  let EvB : Finset (VotingSample L t) := Finset.univ.filter fun ω =>
    0.7 * δ₀ * ((L.layer f).card : ℝ) ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r)
  have hNfPos : (0 : ℝ) < ((L.layer f).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty f))
  have hSubAB : Good.filter (IsFirst f) ⊆ EvA ∪ EvB := by
    intro ω hω
    obtain ⟨hωG, hIsF⟩ := Finset.mem_filter.1 hω
    have hDet := voting_deterministic_lower_bound L hℓ a xStar (choose ω) htpos hτ hxStar
      (Finset.mem_filter.1 hωG).2 (hchoose ω) hIsF.1 hIsF.2
    dsimp only at hDet
    by_cases hA : 0.1 * δ₀ * ((L.layer f).card : ℝ) < gammaSet L t ω f (W f)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      nlinarith [mul_pos hδ₀ hNfPos]
  have hA : (EvA.card : ℝ) ≤
      (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
        Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
    have h0 := prob_single_layer_gamma_gt_le L a xStar hδ₀ hT1 f hSmall
    refine (le_of_eq ?_).trans h0
    exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext ω; simp [EvA, W]))
  have hB : (EvB.card : ℝ) ≤
      (5 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
        Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
    have h0 := prob_tail_layers_gamma_ge_le L a xStar hδ₀ hT1 f hSmall
    refine (le_of_eq ?_).trans h0
    exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext ω; simp [EvB, W]))
  have hUnionAB : ((Good.filter (IsFirst f)).card : ℝ) ≤ (EvA.card : ℝ) + (EvB.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSubAB).trans (Finset.card_union_le _ _)
  have hCardAll : (Fintype.card (VotingSample L t) : ℝ) ≤ 2 * (Good.card : ℝ) := by
    linarith only [hGoodProb]
  have hProbF : ((Good.filter (IsFirst f)).card : ℝ) ≤
      (35 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
        (ε₀ * δ₀ / (4800 * (ℓ : ℝ))) * (2 * (Good.card : ℝ)) := by
    have h1 : ((Good.filter (IsFirst f)).card : ℝ) ≤
        (35 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
          Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
      calc ((Good.filter (IsFirst f)).card : ℝ)
          ≤ (EvA.card : ℝ) + (EvB.card : ℝ) := hUnionAB
        _ ≤ (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
              Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) +
            (5 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
              Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) :=
            add_le_add hA hB
        _ = (35 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
              Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
            ring
    refine h1.trans ?_
    have hc1 : 0 ≤ 35 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg hδ₀.le hNfPos.le)
    have hc2 : 0 ≤ ε₀ * δ₀ / (4800 * (ℓ : ℝ)) :=
      div_nonneg (mul_nonneg hε₀pos.le hδ₀.le) (mul_nonneg (by norm_num) hℓpos.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hExpBound hc1) hCardAll
      (Nat.cast_nonneg _) (mul_nonneg hc1 hc2)
  have hRes : ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ)) ≤
      (ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
    calc ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ))
        ≤ ((35 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
            (ε₀ * δ₀ / (4800 * (ℓ : ℝ))) * (2 * (Good.card : ℝ))) *
            (2 * ((L.layer f).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hProbF (mul_nonneg (by norm_num) hNfPos.le)
      _ = (140 / 4800) * (ε₀ / (ℓ : ℝ)) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) :=
          voting_method2_alg _ _ _ _ _ _ hδ₀.ne' hNfPos.ne' hℓpos.ne'
      _ ≤ (ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
          have h1 : (140 / 4800 : ℝ) * (ε₀ / (ℓ : ℝ)) ≤ ε₀ / (20 * (ℓ : ℝ)) := by
            have heq : ε₀ / (20 * (ℓ : ℝ)) = (1 / 20 : ℝ) * (ε₀ / (ℓ : ℝ)) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hε₀pos.le hℓpos.le)
          have h2 : 0 ≤ (betaTotal L a xStar : ℝ) * (Good.card : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          calc (140 / 4800) * (ε₀ / (ℓ : ℝ)) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ)
              = ((140 / 4800) * (ε₀ / (ℓ : ℝ))) *
                  ((betaTotal L a xStar : ℝ) * (Good.card : ℝ)) := by ring
            _ ≤ (ε₀ / (20 * (ℓ : ℝ))) * ((betaTotal L a xStar : ℝ) * (Good.card : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = _ := by ring
  convert hRes using 3

/-- Pointwise Method 1 / Method 2 error decomposition for a single voting sample `ω`. -/
private theorem voting_pointwise_error_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k)) (hδ₀ : 0 < δ₀) (hτ0 : 0 ≤ τ)
    (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    (choose : VotingSample L t → EuclideanSpace ℝ (Fin k))
    (hchoose : ∀ ω, IsVotingMinimizer L hℓ a t ω (choose ω))
    (τ' : VotingSample L t → ℝ) (hτ'nn : ∀ ω, 0 ≤ τ' ω) (ω : VotingSample L t)
    (hDev : ∀ i : Fin ℓ, ∀ y : EuclideanSpace ℝ (Fin k),
      |(betaLayer L a y i : ℝ) - gammaLayer L a t ω y i| ≤
        (τ + 2 * τ' ω) * ((L.layer i).card : ℝ))
    (SmallLayers : Finset (Fin ℓ))
    (hSmall : ∀ f : Fin ℓ, f ∉ SmallLayers →
      0.01 * δ₀ * ((L.layer f).card : ℝ) ≤ (betaTotal L a xStar : ℝ))
    [DecidablePred fun f : Fin ℓ =>
      (∃ v ∈ L.subspace f, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
        ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0] :
    (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) ≤
      (4 * τ + 8 * τ' ω) * (100 * (betaTotal L a xStar : ℝ) / δ₀) +
      ∑ f ∈ SmallLayers,
        if (∃ v ∈ L.subspace f, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
            ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
        then 2 * ((L.layer f).card : ℝ) else 0 := by
  classical
  have hτ' : 0 ≤ τ' ω := hτ'nn ω
  have hTerm1nn : 0 ≤ (4 * τ + 8 * τ' ω) * (100 * (betaTotal L a xStar : ℝ) / δ₀) := by
    positivity
  have hTerm2nn : 0 ≤ ∑ f ∈ SmallLayers,
      if (∃ v ∈ L.subspace f, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
          ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
      then 2 * ((L.layer f).card : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  by_cases hEq : choose ω = xStar
  · have hsub0 : (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) = 0 := by
      rw [hEq, sub_self]
    rw [hsub0]
    exact add_nonneg hTerm1nn hTerm2nn
  · obtain ⟨f, hfNon, hfPrev⟩ :=
      exists_first_nonOrthogonal L hℓ (isVotingMinimizer_iff.1 (hchoose ω)).1 hxStar hEq
    have hBetaEqPrev : ∀ i : Fin ℓ, i < f →
        betaLayer L a (choose ω) i = betaLayer L a xStar i := by
      intro i hi
      simp only [betaLayer_eq_card_filter]
      congr 1; ext q
      simp only [Finset.mem_filter]
      refine and_congr_right fun hq => ?_
      have h0 := hfPrev i hi (u q) (L.mem_subspace i q hq)
      rw [inner_sub_left, sub_eq_zero] at h0
      simp [h0]
    have hGamEqPrev : ∀ i : Fin ℓ, i < f →
        gammaLayer L a t ω (choose ω) i = gammaLayer L a t ω xStar i := by
      intro i hi
      simp only [gammaLayer_eq]
      have hfeq : (Finset.univ.filter fun p : Fin t =>
            ⟪choose ω, u (ω i p).1⟫_ℝ ≠ a (ω i p).1) =
          Finset.univ.filter fun p : Fin t => ⟪xStar, u (ω i p).1⟫_ℝ ≠ a (ω i p).1 := by
        ext p
        have h0 := hfPrev i hi (u (ω i p).1) (L.mem_subspace i (ω i p).1 (ω i p).2)
        rw [inner_sub_left, sub_eq_zero] at h0
        simp [h0]
      rw [hfeq]
    have hSplitBeta : ∀ y : EuclideanSpace ℝ (Fin k),
        (betaTotal L a y : ℝ) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), (betaLayer L a y i : ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), (betaLayer L a y i : ℝ) := by
      intro y
      rw [betaTotal_eq_sum, Nat.cast_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => i < f)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hDiffGe : (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), (betaLayer L a (choose ω) i : ℝ)) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), (betaLayer L a xStar i : ℝ)) := by
      rw [hSplitBeta (choose ω), hSplitBeta xStar]
      have hprev :
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), (betaLayer L a (choose ω) i : ℝ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), (betaLayer L a xStar i : ℝ) :=
        Finset.sum_congr rfl fun i hi => by rw [hBetaEqPrev i (Finset.mem_filter.1 hi).2]
      linarith
    by_cases hfSmall : f ∈ SmallLayers
    · have hXle : (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) ≤
          2 * ((L.layer f).card : ℝ) := by
        rw [hDiffGe]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i),
            (betaLayer L a (choose ω) i : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), ((L.layer i).card : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            rw [betaLayer_eq_card_filter]; exact Nat.cast_le.2 (Finset.card_filter_le _ _)
        have h2 : (0 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i),
            (betaLayer L a xStar i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith [sum_layer_card_ge_le L f]
      have hSingle : 2 * ((L.layer f).card : ℝ) ≤
          ∑ r ∈ SmallLayers,
            if (∃ v ∈ L.subspace r, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
                ∀ i : Fin ℓ, i < r → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
            then 2 * ((L.layer r).card : ℝ) else 0 := by
        have := Finset.single_le_sum
          (f := fun r =>
            if (∃ v ∈ L.subspace r, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
                ∀ i : Fin ℓ, i < r → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
            then 2 * ((L.layer r).card : ℝ) else 0)
          (fun _ _ => by split_ifs <;> positivity) hfSmall
        split_ifs at this with hCond
        · exact this
        · exact (hCond ⟨hfNon, hfPrev⟩).elim
      linarith
    · have hBigF := hSmall f hfSmall
      have hNfLe : ((L.layer f).card : ℝ) ≤ 100 * (betaTotal L a xStar : ℝ) / δ₀ := by
        rw [le_div_iff₀ hδ₀]; linarith
      have hMinLe : gammaTotal L a t ω (choose ω) ≤ gammaTotal L a t ω xStar :=
        (isVotingMinimizer_iff.1 (hchoose ω)).2 xStar hxStar
      have hSplitGam : ∀ y : EuclideanSpace ℝ (Fin k),
          gammaTotal L a t ω y =
            (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω y i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω y i := by
        intro y
        rw [gammaTotal_eq_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => i < f)]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hSplitGam (choose ω), hSplitGam xStar] at hMinLe
      have hPrevGam :
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω (choose ω) i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω xStar i :=
        Finset.sum_congr rfl fun i hi => hGamEqPrev i (Finset.mem_filter.1 hi).2
      have hGamGeLe :
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω (choose ω) i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω xStar i := by
        linarith
      have hLhs :
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i),
            ((betaLayer L a (choose ω) i : ℝ) - (τ + 2 * τ' ω) * ((L.layer i).card : ℝ)) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω (choose ω) i :=
        Finset.sum_le_sum fun i _ => by
          have := (abs_sub_le_iff.1 (hDev i (choose ω))).1; linarith
      have hRhs :
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω xStar i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i),
            ((betaLayer L a xStar i : ℝ) + (τ + 2 * τ' ω) * ((L.layer i).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => by
          have := (abs_sub_le_iff.1 (hDev i xStar)).2; linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hLhs
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hRhs
      have hGeom := sum_layer_card_ge_le L f
      have hXle : (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) ≤
          (4 * τ + 8 * τ' ω) * ((L.layer f).card : ℝ) := by
        have h1 : (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) ≤
            (2 * (τ + 2 * τ' ω)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), ((L.layer i).card : ℝ) := by
          linarith
        have h2 : (2 * (τ + 2 * τ' ω)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), ((L.layer i).card : ℝ) ≤
            (2 * (τ + 2 * τ' ω)) * (2 * ((L.layer f).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hGeom (by positivity)
        linarith
      have hXle2 : (4 * τ + 8 * τ' ω) * ((L.layer f).card : ℝ) ≤
          (4 * τ + 8 * τ' ω) * (100 * (betaTotal L a xStar : ℝ) / δ₀) :=
        mul_le_mul_of_nonneg_left hNfLe (by positivity)
      linarith

/-- **Second Claim of Lemma `lem:min` (`main.tex:1086, 1372–1472`)**: conditioned on `AllTauGood`
(occurring with probability at least `1/2`), the conditional expected error of any empirical
minimizer `choose ω` is at most `(1 + ε + 1000 * τ / δ₀) * OPT`. -/
theorem voting_expected_error_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ ε : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k))
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ < δ₀ / 100) (hε : 0 < ε)
    (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    (choose : VotingSample L t → EuclideanSpace ℝ (Fin k))
    (hchoose : ∀ ω, IsVotingMinimizer L hℓ a t ω (choose ω))
    [DecidablePred (AllTauGood L τ t)]
    (hGoodProb : (Fintype.card (VotingSample L t) : ℝ) / 2 ≤
      ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ))
    (ht : votingSampleSize k ℓ δ₀ ε ≤ t) :
    let Good := Finset.univ.filter (AllTauGood L τ t)
    ∑ ω ∈ Good, (betaTotal L a (choose ω) : ℝ) ≤
      (1 + ε + 1000 * τ / δ₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
  classical
  intro Good
  set ε₀ : ℝ := min ε 1
  set u₀ : ℝ := ε₀ * δ₀ / 20000
  set δVC : ℝ := u₀ / (4 * (ℓ : ℝ))
  have hε₀pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀le : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀leε : ε₀ ≤ ε := min_le_left ε 1
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
  have hu₀pos : 0 < u₀ := by positivity
  have hu₀10 : u₀ ≤ 10 := by
    have : ε₀ * δ₀ ≤ 1 := by nlinarith
    simp only [u₀]; linarith
  have hδVCpos : 0 < δVC := by positivity
  -- Extract both sample-size inequalities from `ht`.
  have htCh : 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀ ≤ (t : ℝ) := by
    have h1 : Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀) + 1 ≤ t :=
      (votingSampleSize_ge_chernoff k ℓ δ₀ ε).trans ht
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le h1))
  have htVC : uniformConvergenceSampleSize (k + 1) u₀ δVC ≤ (t : ℝ) := by
    have h1 : Nat.ceil (uniformConvergenceSampleSize (k + 1) u₀ δVC) + 1 ≤ t :=
      (votingSampleSize_ge_vc k ℓ δ₀ ε).trans ht
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le h1))
  have hArgGe1 : 1 ≤ 4800 * (ℓ : ℝ) / (ε₀ * δ₀) := by
    rw [one_le_div (mul_pos hε₀pos hδ₀)]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hED1 : ε₀ * δ₀ ≤ 1 := by nlinarith
    nlinarith
  have hT1 : 1 ≤ 0.1 * δ₀ * (t : ℝ) := by
    have hlog0 : 0 ≤ Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀)) := Real.log_nonneg hArgGe1
    have hmul := mul_le_mul_of_nonneg_left htCh hδ₀.le
    rw [mul_div_cancel₀ _ hδ₀.ne'] at hmul
    linarith
  have htpos : 0 < t := by
    by_contra h0; push Not at h0
    have : t = 0 := Nat.eq_zero_of_le_zero h0
    subst this; simp at hT1; linarith
  have hExpBound : Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) ≤ ε₀ * δ₀ / (4800 * (ℓ : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left htCh hδ₀.le
    rw [mul_div_cancel₀ _ hδ₀.ne'] at hmul
    have hle : -(0.1 * δ₀ * (t : ℝ) - 1) ≤ -Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀)) := by linarith
    calc Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1))
        ≤ Real.exp (-Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) := Real.exp_le_exp.2 hle
      _ = (4800 * (ℓ : ℝ) / (ε₀ * δ₀))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε₀ * δ₀ / (4800 * (ℓ : ℝ)) := by rw [inv_div]
  let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
  -- Define the VC bad event `BadVC` on `VotingSample L t`: some layer `i` and some concept in
  -- `hyperplaneConceptClass u a (W i)` or `hyperplaneConceptClass u (fun _ => 0) (W i)` deviates
  -- by at least `u₀`.
  let G1 (i : Fin ℓ) := hyperplaneConceptClass u a (W i)
  let G2 (i : Fin ℓ) := hyperplaneConceptClass u (fun _ => 0) (W i)
  let BadLayer (i : Fin ℓ) (G : ConceptClass (Fin n) Bool)
      (s : Fin t → {q : Fin n // q ∈ L.layer i}) : Prop :=
    ∃ g ∈ G, u₀ ≤ |((Finset.univ.filter fun p : Fin t => g (s p).1 = true).card : ℝ) / (t : ℝ) -
      (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)|
  let BadVC : Finset (VotingSample L t) :=
    Finset.univ.filter fun ω => ∃ i : Fin ℓ, BadLayer i (G1 i) (ω i) ∨ BadLayer i (G2 i) (ω i)
  -- Bound `|BadVC| ≤ (u₀ / 2) * |VotingSample L t|`.
  have hBadVCCard : (BadVC.card : ℝ) ≤ (u₀ / 2) * (Fintype.card (VotingSample L t) : ℝ) := by
    have h1 := badVC_card_le L a W hu₀pos hu₀10 hδVCpos htVC
    have hcoeff : 2 * (ℓ : ℝ) * δVC = u₀ / 2 := by simp only [δVC]; field_simp; ring
    rw [hcoeff] at h1
    refine (le_of_eq ?_).trans h1
    exact congrArg (fun m : ℕ => (m : ℝ))
      (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
  -- Define the 2-valued deviation variable `τ'(ω) = if ω ∈ BadVC then 1 else u₀`.
  let τ' (ω : VotingSample L t) : ℝ := if ω ∈ BadVC then 1 else u₀
  have hDevAll : ∀ ω ∈ Good, ∀ i : Fin ℓ, ∀ y : EuclideanSpace ℝ (Fin k),
      |(betaLayer L a y i : ℝ) - gammaLayer L a t ω y i| ≤
        (τ + 2 * τ' ω) * ((L.layer i).card : ℝ) := by
    intro ω hωG i y
    have hgood : AllTauGood L τ t ω := (Finset.mem_filter.1 hωG).2
    by_cases hbad : ω ∈ BadVC
    · simp only [τ', hbad, ↓reduceIte]
      exact abs_betaLayer_sub_gammaLayer_le L a xStar y htpos hgood i
        ((abs_gammaSet_sub_card_le L htpos ω i _ (Finset.filter_subset _ _)).trans (by linarith))
        ((abs_gammaSet_sub_card_le L htpos ω i _ (Finset.filter_subset _ _)).trans (by linarith))
    · simp only [τ', hbad, ↓reduceIte]
      have hNotBad : ¬ BadLayer i (G1 i) (ω i) ∧ ¬ BadLayer i (G2 i) (ω i) := by
        have h1 : ¬ ∃ j : Fin ℓ, BadLayer j (G1 j) (ω j) ∨ BadLayer j (G2 j) (ω j) := fun h =>
          hbad (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        push Not at h1
        exact h1 i
      have hNiPos : (0 : ℝ) < ((L.layer i).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty i))
      have hB1 : |gammaSet L t ω i ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q) -
          (((L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q).card : ℝ)| ≤
          u₀ * ((L.layer i).card : ℝ) := by
        let g : Fin n → Bool := fun q => decide (q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q)
        have hg : g ∈ G1 i := mem_hyperplaneConceptClass_iff.2 ⟨y, fun q => by simp [g]⟩
        have hlt : |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)| < u₀ := by
          by_contra hge; push Not at hge
          exact hNotBad.1 ⟨g, hg, hge⟩
        have habs :
            |(((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)) *
            ((L.layer i).card : ℝ)| ≤ u₀ * ((L.layer i).card : ℝ) := by
          rw [abs_mul, abs_of_pos hNiPos]
          exact mul_le_mul_of_nonneg_right hlt.le hNiPos.le
        have heq1 : ((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) *
            ((L.layer i).card : ℝ) =
            gammaSet L t ω i ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q) := by
          simp only [gammaSet_eq, g]
          have hfeq :
              (Finset.univ.filter fun p : Fin t =>
                decide ((ω i p).1 ∈ W i ∧ ⟪y, u (ω i p).1⟫_ℝ = a (ω i p).1) = true) =
              Finset.univ.filter fun p : Fin t =>
                (ω i p).1 ∈ (L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q := by
            ext p; simp
          rw [hfeq]; ring
        have heq2 : ((L.layer i).filter fun q => g q = true).card =
            ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q).card := by
          have hs : ((L.layer i).filter fun q => g q = true) =
              (L.layer i).filter fun q => q ∈ W i ∧ ⟪y, u q⟫_ℝ = a q := by
            ext q; simp [g]
          rw [hs]
        rw [sub_mul, div_mul_cancel₀ _ hNiPos.ne', heq1, heq2] at habs
        exact habs
      have hB2 : |gammaSet L t ω i ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0) -
          (((L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0).card : ℝ)| ≤
          u₀ * ((L.layer i).card : ℝ) := by
        let g : Fin n → Bool := fun q => decide (q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0)
        have hg : g ∈ G2 i := mem_hyperplaneConceptClass_iff.2 ⟨y - xStar, fun q => by simp [g]⟩
        have hlt : |((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)| < u₀ := by
          by_contra hge; push Not at hge
          exact hNotBad.2 ⟨g, hg, hge⟩
        have habs :
            |(((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) -
            (((L.layer i).filter fun q => g q = true).card : ℝ) / ((L.layer i).card : ℝ)) *
            ((L.layer i).card : ℝ)| ≤ u₀ * ((L.layer i).card : ℝ) := by
          rw [abs_mul, abs_of_pos hNiPos]
          exact mul_le_mul_of_nonneg_right hlt.le hNiPos.le
        have heq1 : ((Finset.univ.filter fun p : Fin t => g (ω i p).1 = true).card : ℝ) / (t : ℝ) *
            ((L.layer i).card : ℝ) =
            gammaSet L t ω i ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0) := by
          simp only [gammaSet_eq, g]
          have hfeq :
              (Finset.univ.filter fun p : Fin t =>
                decide ((ω i p).1 ∈ W i ∧ ⟪y - xStar, u (ω i p).1⟫_ℝ = 0) = true) =
              Finset.univ.filter fun p : Fin t =>
                (ω i p).1 ∈ (L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0 := by
            ext p; simp
          rw [hfeq]; ring
        have heq2 : ((L.layer i).filter fun q => g q = true).card =
            ((L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0).card := by
          have hs : ((L.layer i).filter fun q => g q = true) =
              (L.layer i).filter fun q => q ∈ W i ∧ ⟪y - xStar, u q⟫_ℝ = 0 := by
            ext q; simp [g]
          rw [hs]
        rw [sub_mul, div_mul_cancel₀ _ hNiPos.ne', heq1, heq2] at habs
        exact habs
      exact abs_betaLayer_sub_gammaLayer_le L a xStar y htpos hgood i hB1 hB2
  -- Define `IsFirst f ω`: `choose ω ≠ xStar` and `f` is the first non-orthogonal layer.
  let IsFirst (f : Fin ℓ) (ω : VotingSample L t) : Prop :=
    (∃ v ∈ L.subspace f, ⟪choose ω - xStar, v⟫_ℝ ≠ 0) ∧
      ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪choose ω - xStar, v⟫_ℝ = 0
  -- Split `X ω = (betaTotal (choose ω) : ℝ) - (betaTotal xStar : ℝ)` into Method 1 and Method 2.
  let SmallLayers : Finset (Fin ℓ) :=
    Finset.univ.filter fun f : Fin ℓ =>
      (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer f).card : ℝ)
  -- **Pointwise bound** for every `ω ∈ Good`:
  -- `X ω ≤ (4 τ + 8 τ' ω) * (100 OPT / δ₀) + ∑_{f ∈ SmallLayers} 1_{IsFirst f ω} * (2 n_f)`.
  have hPointwise : ∀ ω ∈ Good,
      (betaTotal L a (choose ω) : ℝ) - (betaTotal L a xStar : ℝ) ≤
        (4 * τ + 8 * τ' ω) * (100 * (betaTotal L a xStar : ℝ) / δ₀) +
        ∑ f ∈ SmallLayers, if IsFirst f ω then 2 * ((L.layer f).card : ℝ) else 0 := by
    intro ω hωG
    exact voting_pointwise_error_le L hℓ a xStar hδ₀ hτ0 hxStar choose hchoose τ'
      (fun ω' => by simp only [τ']; split_ifs <;> linarith) ω (hDevAll ω hωG) SmallLayers
      (fun f hf => by
        by_contra hlt; push Not at hlt
        exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ f, hlt⟩))
  -- Now sum `hPointwise` over `ω ∈ Good`!
  have hSumPoint := Finset.sum_le_sum fun ω hω => hPointwise ω hω
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSumPoint
  -- Bound Term 1: `∑_{ω ∈ Good} (4 τ + 8 τ' ω) * (100 OPT / δ₀)`.
  have hSumTau' : ∑ ω ∈ Good, τ' ω ≤ (2 * u₀) * (Good.card : ℝ) := by
    have hsplit : ∑ ω ∈ Good, τ' ω ≤
        ∑ ω ∈ Good, (u₀ + if ω ∈ BadVC then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun ω _ => by
        simp only [τ']; split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole] at hsplit
    have hCardBad : ((Good.filter fun ω => ω ∈ BadVC).card : ℝ) ≤ (BadVC.card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card fun ω hω => (Finset.mem_filter.1 hω).2)
    have hCardAll : (Fintype.card (VotingSample L t) : ℝ) ≤ 2 * (Good.card : ℝ) := by
      linarith only [hGoodProb]
    have hBadG : (BadVC.card : ℝ) ≤ u₀ * (Good.card : ℝ) := by
      calc (BadVC.card : ℝ)
          ≤ (u₀ / 2) * (Fintype.card (VotingSample L t) : ℝ) := hBadVCCard
        _ ≤ (u₀ / 2) * (2 * (Good.card : ℝ)) := mul_le_mul_of_nonneg_left hCardAll (by positivity)
        _ = u₀ * (Good.card : ℝ) := by ring
    linarith
  have hTerm1 : ∑ ω ∈ Good, (4 * τ + 8 * τ' ω) * (100 * (betaTotal L a xStar : ℝ) / δ₀) ≤
      (400 * τ / δ₀ + 0.08 * ε₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hinner : (Good.card : ℝ) * (4 * τ) + 8 * ∑ ω ∈ Good, τ' ω ≤
        (4 * τ + 16 * u₀) * (Good.card : ℝ) := by linarith
    calc ((Good.card : ℝ) * (4 * τ) + 8 * ∑ ω ∈ Good, τ' ω) *
            (100 * (betaTotal L a xStar : ℝ) / δ₀)
        ≤ ((4 * τ + 16 * u₀) * (Good.card : ℝ)) *
            (100 * (betaTotal L a xStar : ℝ) / δ₀) :=
          mul_le_mul_of_nonneg_right hinner (by positivity)
      _ = (400 * τ / δ₀ + 0.08 * ε₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
          simp only [u₀]; field_simp; ring
  -- Bound Term 2: `∑_{f ∈ SmallLayers} (2 n_f) * |{ω ∈ Good | IsFirst f ω}|`.
  have hEachSmall : ∀ f ∈ SmallLayers,
      ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ)) ≤
        (ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
    intro f hfS
    exact voting_method2_layer_bound L hℓ a xStar hδ₀ hτ hε₀pos htpos hT1 hxStar choose
      hchoose hGoodProb hExpBound f (Finset.mem_filter.1 hfS).2
  have hTerm2 : ∑ ω ∈ Good, ∑ f ∈ SmallLayers,
        (if IsFirst f ω then 2 * ((L.layer f).card : ℝ) else 0) ≤
      (0.05 * ε₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
    rw [Finset.sum_comm]
    have hRew : ∀ f ∈ SmallLayers,
        ∑ ω ∈ Good, (if IsFirst f ω then 2 * ((L.layer f).card : ℝ) else 0) =
          ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ)) := by
      intro f _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc ∑ f ∈ SmallLayers, ∑ ω ∈ Good,
            (if IsFirst f ω then 2 * ((L.layer f).card : ℝ) else 0)
        = ∑ f ∈ SmallLayers, ((Good.filter (IsFirst f)).card : ℝ) * (2 * ((L.layer f).card : ℝ)) :=
          Finset.sum_congr rfl hRew
      _ ≤ ∑ _f ∈ SmallLayers,
            ((ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ)) :=
          Finset.sum_le_sum hEachSmall
      _ = (SmallLayers.card : ℝ) *
            ((ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * ((ε₀ / (20 * (ℓ : ℝ))) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : SmallLayers.card ≤ ℓ := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le
              (Finset.univ : Finset (Fin ℓ))
              (fun f => (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer f).card : ℝ))
          exact_mod_cast hle
      _ = (0.05 * ε₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by field_simp; ring
  have hConstSum : ∑ _ω ∈ Good, (betaTotal L a xStar : ℝ) =
      (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hConstSum] at hSumPoint
  have hFinalCoeff : 1 + 0.13 * ε₀ + 400 * τ / δ₀ ≤ 1 + ε + 1000 * τ / δ₀ := by
    have hτnn : 0 ≤ τ / δ₀ := div_nonneg hτ0 hδ₀.le
    have hτle : 400 * τ / δ₀ ≤ 1000 * τ / δ₀ := by
      rw [mul_div_assoc, mul_div_assoc]; linarith only [hτnn]
    linarith only [hε₀pos, hε₀leε, hτle]
  have hNN : 0 ≤ (betaTotal L a xStar : ℝ) * (Good.card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ∑ ω ∈ Good, (betaTotal L a (choose ω) : ℝ)
      ≤ (1 + 0.13 * ε₀ + 400 * τ / δ₀) * ((betaTotal L a xStar : ℝ) * (Good.card : ℝ)) := by
        linarith only [hSumPoint, hTerm1, hTerm2]
    _ ≤ (1 + ε + 1000 * τ / δ₀) * ((betaTotal L a xStar : ℝ) * (Good.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hFinalCoeff hNN
    _ = (1 + ε + 1000 * τ / δ₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) := by ring

/-! ### Combined Lemma `lem:min` (`main.tex:1071–1088`) -/

/-- **Lemma `lem:min` (`main.tex:1071–1088`)**: for every `δ₀ ∈ (0, 1]` with `2 k δ₀ ≤ 1/2`,
`0 ≤ τ < δ₀ / 100`, `ε > 0`, and `ℓ > 0`, there exists a polynomial sample size
`t = votingSampleSize k ℓ δ₀ ε ≤ 10^16 * ((k + 1) * ℓ / (min ε 1 * δ₀))^3` such that for any
`LayerSystem` `L`, target vector `xStar ∈ L.subspace (ℓ - 1)`, and arbitrary tie-breaking empirical
minimizer `choose`, conditioned on `AllTauGood` (occurring with probability at least `1/2`), both:
1. `Pr[choose ω ≠ xStar | AllTauGood] ≤ 200 * OPT / (δ₀ * n_{ℓ-1})`, and
2. `E[β(choose ω) | AllTauGood] ≤ (1 + ε + 1000 * τ / δ₀) * OPT`. -/
theorem voting_lemma {k ℓ : ℕ} (hℓ : 0 < ℓ) {δ₀ τ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ < δ₀ / 100) (hε : 0 < ε) :
    ∃ t : ℕ,
      (t : ℝ) ≤ (10 ^ 16 : ℝ) * (((k : ℝ) + 1) * (ℓ : ℝ) / (min ε 1 * δ₀)) ^ 3 ∧
      ∀ {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin k)) (a : Fin n → ℝ)
        (xStar : EuclideanSpace ℝ (Fin k)) (L : LayerSystem u δ₀ ℓ)
        (_hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
        (choose : VotingSample L t → EuclideanSpace ℝ (Fin k))
        (_hchoose : ∀ ω, IsVotingMinimizer L hℓ a t ω (choose ω))
        [DecidablePred (AllTauGood L τ t)]
        [DecidablePred fun ω : VotingSample L t => choose ω ≠ xStar]
        (_hGoodProb : (Fintype.card (VotingSample L t) : ℝ) / 2 ≤
          ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ)),
        let Good := Finset.univ.filter (AllTauGood L τ t)
        ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
          (200 * (betaTotal L a xStar : ℝ) /
            (δ₀ * ((L.layer ⟨ℓ - 1, by omega⟩).card : ℝ))) * (Good.card : ℝ) ∧
        ∑ ω ∈ Good, (betaTotal L a (choose ω) : ℝ) ≤
          (1 + ε + 1000 * τ / δ₀) * (betaTotal L a xStar : ℝ) * (Good.card : ℝ) :=
  ⟨votingSampleSize k ℓ δ₀ ε, votingSampleSize_le_poly hℓ hδ₀ hδ₀1 hε,
    fun _u a xStar L hxStar choose hchoose _ _ hGoodProb =>
      ⟨voting_mistake_prob_le L hℓ a xStar hδ₀ hδ₀1 hτ hε hxStar choose hchoose hGoodProb le_rfl,
       voting_expected_error_le L hℓ a xStar hδ₀ hδ₀1 hτ0 hτ hε hxStar choose hchoose
          hGoodProb le_rfl⟩⟩

end Papers.arxiv_2311_00892
