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

public import CslibFrontier.MachineLearning.PACLearning.VCUniformConvergence
public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.Phase1Samples
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voting Lemma Core Infrastructure and First Claim (`lem:min`, `main.tex` §4.2 & §4.5)

Formalizes Lemma `lem:min` (`main.tex:1071–1088, 1285–1473`): given a `LayerSystem` with parameter
`δ₀` and `2 k δ₀ ≤ 1/2`, `t` independent uniform samples per layer, and any empirical-error
minimizer `x` over `L.subspace (ℓ - 1)`, conditioned on `AllTauGood` (occurring with probability
at least `1/2`):

1. `Pr[x ≠ x*] ≤ 200 * OPT / (δ₀ * n_{ℓ-1})` (`voting_mistake_prob_le`).
2. `E[β(x)] ≤ (1 + ε + 1000 * τ / δ₀) * OPT` (`voting_expected_error_le`).

Two repairs relative to the informal proof in `main.tex:1374–1453` are incorporated:
* In the empirical deviation bound for `{q ∈ N_i | ⟪y, u q⟫ = a q} = (N_y \ (N_y ∩ W_i)) ∪ W_{i,y}`
  (`main.tex:1382`), VC uniform convergence is applied to both `{W_{i,y}}_y` and `{N_y ∩ W_i}_y`
  (each of VC dimension at most `k + 1` via `vcDim_hyperplanes_le`).
* In Method 2 (`main.tex:1437–1451`), rather than discarding layers `f + 2, ..., ℓ`, a single
  weighted Chernoff bound is applied to `∑_{r > f} γ_r(W_r)` with weights `n_r / n_{f+1} ∈ [0, 1]`.

## Main definitions

* `VotingSample`: sample space `∀ j : Fin ℓ, Fin t → {q : Fin n // q ∈ L.layer j}`.
* `betaLayer`, `betaTotal`, `gammaSet`, `gammaLayer`, `gammaTotal`: true and empirical errors.
* `AllTauGood`, `IsVotingMinimizer`, `votingSampleSize`: goodness event, minimizer predicate, and
  explicit polynomial sample count.

## Main results

* `exists_voting_minimizer`: a voting minimizer exists for every sample tuple.
* `voting_eq_target_of_gamma_le`: deterministic Claim (`main.tex:1332–1355`).
* `voting_mistake_prob_le`: First Claim of Lemma `lem:min` (`main.tex:1085, 1325–1370`).
* `voting_expected_error_le`: Second Claim of Lemma `lem:min` (`main.tex:1086, 1372–1472`).
* `voting_lemma`: combined statement of Lemma `lem:min` with explicit polynomial sample bound.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Cslib.MachineLearning.PACLearning
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Core voting definitions (`main.tex:1073–1082, 1291–1322`) -/

/-- Sample space of `t` uniform draws from each layer of `L`. -/
abbrev VotingSample {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (t : ℕ) : Type :=
  ∀ j : Fin ℓ, Fin t → {q : Fin n // q ∈ L.layer j}

/-- Number of errors `β_j(y) = |{q ∈ N_j | ⟪y, u q⟫ ≠ a q}|` on layer `j` (`main.tex:1297`). -/
noncomputable def betaLayer {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin k)) (j : Fin ℓ) : ℕ := by
  classical
  exact ((L.layer j).filter fun q => ⟪y, u q⟫_ℝ ≠ a q).card

/-- Total error `β(y) = ∑_j β_j(y)` across all layers of `L` (`main.tex:1303`). -/
noncomputable def betaTotal {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℕ :=
  ∑ j : Fin ℓ, betaLayer L a y j

/-- Empirical size estimate `γ_j(E) = |{p : ω j p ∈ E}| * n_j / t` (`main.tex:1317`). -/
noncomputable def gammaSet {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (t : ℕ) (ω : VotingSample L t) (j : Fin ℓ)
    (E : Finset (Fin n)) : ℝ :=
  ((Finset.univ.filter fun p : Fin t => (ω j p).1 ∈ E).card : ℝ) *
    ((L.layer j).card : ℝ) / (t : ℝ)

/-- Empirical error estimate `γ_j(y)` on layer `j` (`main.tex:1299–1301`). -/
noncomputable def gammaLayer {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t)
    (y : EuclideanSpace ℝ (Fin k)) (j : Fin ℓ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Fin t => ⟪y, u (ω j p).1⟫_ℝ ≠ a (ω j p).1).card : ℝ) *
    ((L.layer j).card : ℝ) / (t : ℝ)

/-- Total empirical error estimate `γ(y) = ∑_j γ_j(y)` (`main.tex:1080, 1303`). -/
noncomputable def gammaTotal {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin ℓ, gammaLayer L a t ω y j

/-- The event that the samples in every layer `j` are `τ`-good (`main.tex:1081`). -/
def AllTauGood {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (τ : ℝ) (t : ℕ) (ω : VotingSample L t) : Prop :=
  ∀ j : Fin ℓ, IsTauGoodLayer u (L.layer j) τ (fun p => (ω j p).1)

/-- Predicate that `x` minimizes the empirical error `γ(y)` over `L.subspace (ℓ - 1)`
(`main.tex:1080`). -/
def IsVotingMinimizer {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t)
    (x : EuclideanSpace ℝ (Fin k)) : Prop :=
  x ∈ L.subspace ⟨ℓ - 1, by omega⟩ ∧
    ∀ y ∈ L.subspace ⟨ℓ - 1, by omega⟩, gammaTotal L a t ω x ≤ gammaTotal L a t ω y

/-- Explicit polynomial sample size `t` for Lemma `lem:min` (`main.tex:1072`). -/
noncomputable def votingSampleSize (k ℓ : ℕ) (δ₀ ε : ℝ) : ℕ :=
  let ε₀ : ℝ := min ε 1
  let u₀ : ℝ := ε₀ * δ₀ / 20000
  let δVC : ℝ := u₀ / (4 * (ℓ : ℝ))
  let tChernoff : ℕ := Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀) + 1
  let tVC : ℕ := Nat.ceil (uniformConvergenceSampleSize (k + 1) u₀ δVC) + 1
  max tChernoff tVC

/-- Equation lemma for `betaLayer`. -/
theorem betaLayer_eq_card_filter {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin k)) (j : Fin ℓ)
    [DecidableEq ℝ] :
    betaLayer L a y j = ((L.layer j).filter fun q => ⟪y, u q⟫_ℝ ≠ a q).card := by
  classical
  unfold betaLayer
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Equation lemma for `betaTotal`. -/
theorem betaTotal_eq_sum {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    betaTotal L a y = ∑ j : Fin ℓ, betaLayer L a y j := by rfl

/-- Characterization of `AllTauGood`. -/
theorem allTauGood_iff {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    {L : LayerSystem u δ₀ ℓ} {τ : ℝ} {t : ℕ} {ω : VotingSample L t} :
    AllTauGood L τ t ω ↔ ∀ j : Fin ℓ, IsTauGoodLayer u (L.layer j) τ (fun p => (ω j p).1) := by
  rfl

/-- Characterization of `IsVotingMinimizer`. -/
theorem isVotingMinimizer_iff {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    {L : LayerSystem u δ₀ ℓ} {hℓ : 0 < ℓ} {a : Fin n → ℝ} {t : ℕ} {ω : VotingSample L t}
    {x : EuclideanSpace ℝ (Fin k)} :
    IsVotingMinimizer L hℓ a t ω x ↔
      x ∈ L.subspace ⟨ℓ - 1, by omega⟩ ∧
        ∀ y ∈ L.subspace ⟨ℓ - 1, by omega⟩, gammaTotal L a t ω x ≤ gammaTotal L a t ω y := by
  rfl

/-- Equation lemma for `gammaSet`. -/
theorem gammaSet_eq {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (t : ℕ) (ω : VotingSample L t) (j : Fin ℓ) (E : Finset (Fin n)) :
    gammaSet L t ω j E =
      ((Finset.univ.filter fun p : Fin t => (ω j p).1 ∈ E).card : ℝ) *
        ((L.layer j).card : ℝ) / (t : ℝ) := by rfl

/-- Equation lemma for `gammaLayer`. -/
theorem gammaLayer_eq {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t)
    (y : EuclideanSpace ℝ (Fin k)) (j : Fin ℓ) [DecidableEq ℝ] :
    gammaLayer L a t ω y j =
      ((Finset.univ.filter fun p : Fin t => ⟪y, u (ω j p).1⟫_ℝ ≠ a (ω j p).1).card : ℝ) *
        ((L.layer j).card : ℝ) / (t : ℝ) := by
  classical
  unfold gammaLayer
  congr 3
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Equation lemma for `gammaTotal`. -/
theorem gammaTotal_eq_sum {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t)
    (y : EuclideanSpace ℝ (Fin k)) :
    gammaTotal L a t ω y = ∑ j : Fin ℓ, gammaLayer L a t ω y j := by rfl

/-- The Chernoff component of `votingSampleSize`. -/
theorem votingSampleSize_ge_chernoff (k ℓ : ℕ) (δ₀ ε : ℝ) :
    Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (min ε 1 * δ₀))) / δ₀) + 1 ≤
      votingSampleSize k ℓ δ₀ ε := by exact le_max_left _ _

/-- The VC uniform-convergence component of `votingSampleSize`. -/
theorem votingSampleSize_ge_vc (k ℓ : ℕ) (δ₀ ε : ℝ) :
    Nat.ceil (uniformConvergenceSampleSize (k + 1) (min ε 1 * δ₀ / 20000)
      ((min ε 1 * δ₀ / 20000) / (4 * (ℓ : ℝ)))) + 1 ≤
      votingSampleSize k ℓ δ₀ ε := by exact le_max_right _ _

/-- For every sample tuple `ω`, the empirical objective `gammaTotal` attains its minimum on
`L.subspace (ℓ - 1)`, since it takes only finitely many values. -/
theorem exists_voting_minimizer {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ) (a : Fin n → ℝ) (t : ℕ) (ω : VotingSample L t) :
    ∃ x : EuclideanSpace ℝ (Fin k), IsVotingMinimizer L hℓ a t ω x := by
  classical
  let Tlast := L.subspace ⟨ℓ - 1, by omega⟩
  -- Every `y ∈ Tlast` determines a Boolean error pattern on `Fin ℓ × Fin t`.
  let pat (y : EuclideanSpace ℝ (Fin k)) : Fin ℓ × Fin t → Bool :=
    fun jp => decide (⟪y, u (ω jp.1 jp.2).1⟫_ℝ ≠ a (ω jp.1 jp.2).1)
  let score (b : Fin ℓ × Fin t → Bool) : ℝ :=
    ∑ j : Fin ℓ,
      ((Finset.univ.filter fun p : Fin t => b (j, p) = true).card : ℝ) *
        ((L.layer j).card : ℝ) / (t : ℝ)
  have hscore : ∀ y : EuclideanSpace ℝ (Fin k), gammaTotal L a t ω y = score (pat y) := by
    intro y
    simp only [gammaTotal, gammaLayer, score, pat, decide_eq_true_eq]
  let P : Finset (Fin ℓ × Fin t → Bool) :=
    Finset.univ.filter fun b => ∃ y ∈ Tlast, pat y = b
  have hPne : P.Nonempty := ⟨pat 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, Tlast.zero_mem, rfl⟩⟩
  obtain ⟨b₀, hb₀P, hb₀min⟩ := Finset.exists_min_image P score hPne
  obtain ⟨x, hxT, hpatx⟩ := (Finset.mem_filter.1 hb₀P).2
  refine ⟨x, hxT, fun y hyT => ?_⟩
  rw [hscore x, hscore y, hpatx]
  exact hb₀min (pat y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hyT, rfl⟩)

/-- Explicit polynomial upper bound on `votingSampleSize`: for `0 < ℓ`, `0 < δ₀ ≤ 1`, `0 < ε`,
`votingSampleSize k ℓ δ₀ ε` is polynomial in `(k + 1) * ℓ / (min ε 1 * δ₀)`. -/
theorem votingSampleSize_le_poly {k ℓ : ℕ} (hℓ : 0 < ℓ) {δ₀ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hε : 0 < ε) :
    (votingSampleSize k ℓ δ₀ ε : ℝ) ≤
      (10 ^ 16 : ℝ) * (((k : ℝ) + 1) * (ℓ : ℝ) / (min ε 1 * δ₀)) ^ 3 := by
  set ε₀ : ℝ := min ε 1
  have hε₀pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀le : ε₀ ≤ 1 := min_le_right ε 1
  have hℓpos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hEDpos : 0 < ε₀ * δ₀ := mul_pos hε₀pos hδ₀
  have hEDle : ε₀ * δ₀ ≤ 1 := by nlinarith
  set M : ℝ := ((k : ℝ) + 1) * (ℓ : ℝ) / (ε₀ * δ₀)
  have hM1 : 1 ≤ M := by
    rw [le_div_iff₀ hEDpos, one_mul]
    have hkl : (1 : ℝ) ≤ ((k : ℝ) + 1) * (ℓ : ℝ) := one_le_mul_of_one_le_of_one_le hk1 hℓpos
    linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hlog : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx =>
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hinvD : 1 / δ₀ ≤ M := by
    rw [div_le_div_iff₀ hδ₀ hEDpos]
    have : ε₀ * δ₀ ≤ δ₀ := by nlinarith
    have hkl : (1 : ℝ) ≤ ((k : ℝ) + 1) * (ℓ : ℝ) := one_le_mul_of_one_le_of_one_le hk1 hℓpos
    nlinarith
  have hLdiv : (ℓ : ℝ) / (ε₀ * δ₀) ≤ M := by
    rw [div_le_div_iff₀ hEDpos hEDpos]
    have := mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (α := ℝ) ℓ)
    nlinarith
  have h1div : 1 / (ε₀ * δ₀) ≤ M := by
    have : (1 : ℝ) / (ε₀ * δ₀) ≤ (ℓ : ℝ) / (ε₀ * δ₀) :=
      div_le_div_of_nonneg_right hℓpos hEDpos.le
    exact this.trans hLdiv
  -- Bound the Chernoff term.
  have hCh : ((Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀) + 1 : ℕ) : ℝ) ≤
      (10 ^ 16 : ℝ) * M ^ 3 := by
    have harg : 0 < 4800 * (ℓ : ℝ) / (ε₀ * δ₀) := by positivity
    have hlog1 : Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀)) ≤ 4800 * M := by
      calc Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))
          ≤ 4800 * (ℓ : ℝ) / (ε₀ * δ₀) := hlog _ harg
        _ = 4800 * ((ℓ : ℝ) / (ε₀ * δ₀)) := by ring
        _ ≤ 4800 * M := by nlinarith
    have hinner : 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀ ≤ 48010 * M ^ 2 := by
      have hnum : 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) ≤ 48010 * M := by nlinarith
      calc 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀
          = (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀)))) * (1 / δ₀) := by ring
        _ ≤ (48010 * M) * M := by
            have hnn : 0 ≤ 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) := by
              have hge1 : 1 ≤ 4800 * (ℓ : ℝ) / (ε₀ * δ₀) := by
                rw [le_div_iff₀ hEDpos]; nlinarith
              have := Real.log_nonneg hge1
              linarith
            exact mul_le_mul hnum hinvD (by positivity) (by positivity)
        _ = 48010 * M ^ 2 := by ring
    have hceil : (Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀) : ℝ) ≤
        48010 * M ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by
        have hge1 : 1 ≤ 4800 * (ℓ : ℝ) / (ε₀ * δ₀) := by rw [le_div_iff₀ hEDpos]; nlinarith
        have := Real.log_nonneg hge1
        positivity)).le.trans (by linarith)
    push_cast
    nlinarith
  -- Bound the VC term.
  set u₀ : ℝ := ε₀ * δ₀ / 20000
  set δVC : ℝ := u₀ / (4 * (ℓ : ℝ))
  have hu₀pos : 0 < u₀ := by positivity
  have hδVCpos : 0 < δVC := by positivity
  have hVC : ((Nat.ceil (uniformConvergenceSampleSize (k + 1) u₀ δVC) + 1 : ℕ) : ℝ) ≤
      (10 ^ 16 : ℝ) * M ^ 3 := by
    have hdef : uniformConvergenceSampleSize (k + 1) u₀ δVC =
        (16 / u₀ ^ 2) * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (10 / u₀) + Real.log (4 / δVC)) := rfl
    have hinvU : 1 / u₀ ≤ 20000 * M := by
      have : 1 / u₀ = 20000 * (1 / (ε₀ * δ₀)) := by simp only [u₀]; field_simp
      rw [this]; nlinarith
    have hlogU : Real.log (10 / u₀) ≤ 200000 * M := by
      calc Real.log (10 / u₀) ≤ 10 / u₀ := hlog _ (by positivity)
        _ = 10 * (1 / u₀) := by ring
        _ ≤ 200000 * M := by nlinarith
    have hlogD : Real.log (4 / δVC) ≤ 320000 * M := by
      have h4 : 4 / δVC = 320000 * ((ℓ : ℝ) / (ε₀ * δ₀)) := by
        simp only [δVC, u₀]; field_simp; ring
      calc Real.log (4 / δVC) ≤ 4 / δVC := hlog _ (by positivity)
        _ = 320000 * ((ℓ : ℝ) / (ε₀ * δ₀)) := h4
        _ ≤ 320000 * M := by nlinarith
    have h16 : 16 / u₀ ^ 2 ≤ 6400000000 * M ^ 2 := by
      have hsq : (1 / u₀) ^ 2 ≤ (20000 * M) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinvU 2
      have heq : 16 / u₀ ^ 2 = 16 * (1 / u₀) ^ 2 := by ring
      rw [heq]; nlinarith
    have hKinvU : ((k + 1 : ℕ) : ℝ) * (16 / u₀ ^ 2) ≤ 6400000000 * M ^ 2 := by
      have h1 : ((k + 1 : ℕ) : ℝ) / (ε₀ * δ₀) ≤ M := by
        push_cast
        have : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * (ℓ : ℝ) :=
          le_mul_of_one_le_right (by positivity) hℓpos
        exact div_le_div_of_nonneg_right this hEDpos.le
      have heq : ((k + 1 : ℕ) : ℝ) * (16 / u₀ ^ 2) =
          6400000000 * (((k + 1 : ℕ) : ℝ) / (ε₀ * δ₀)) * (1 / (ε₀ * δ₀)) := by
        simp only [u₀]; field_simp; ring
      rw [heq]
      have hmul : (((k + 1 : ℕ) : ℝ) / (ε₀ * δ₀)) * (1 / (ε₀ * δ₀)) ≤ M * M :=
        mul_le_mul h1 h1div (by positivity) (by positivity)
      calc 6400000000 * (((k + 1 : ℕ) : ℝ) / (ε₀ * δ₀)) * (1 / (ε₀ * δ₀))
          = 6400000000 * ((((k + 1 : ℕ) : ℝ) / (ε₀ * δ₀)) * (1 / (ε₀ * δ₀))) := by ring
        _ ≤ 6400000000 * (M * M) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 6400000000 * M ^ 2 := by ring
    have hlogUnn : 0 ≤ Real.log (10 / u₀) := Real.log_nonneg (by
      rw [one_le_div hu₀pos]; simp only [u₀]; linarith)
    have hlogDnn : 0 ≤ Real.log (4 / δVC) := Real.log_nonneg (by
      rw [one_le_div hδVCpos]; simp only [δVC, u₀]
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (ℓ : ℝ) := hℓpos
      nlinarith)
    have hTerm1 : (16 / u₀ ^ 2) * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (10 / u₀)) ≤
        (2 * 6400000000 * 200000 : ℝ) * M ^ 3 := by
      have heq : (16 / u₀ ^ 2) * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (10 / u₀)) =
          2 * ((((k + 1 : ℕ) : ℝ) * (16 / u₀ ^ 2)) * Real.log (10 / u₀)) := by ring
      rw [heq]
      have hmul := mul_le_mul hKinvU hlogU hlogUnn (by positivity)
      calc 2 * ((((k + 1 : ℕ) : ℝ) * (16 / u₀ ^ 2)) * Real.log (10 / u₀))
          ≤ 2 * ((6400000000 * M ^ 2) * (200000 * M)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = (2 * 6400000000 * 200000 : ℝ) * M ^ 3 := by ring
    have hTerm2 : (16 / u₀ ^ 2) * Real.log (4 / δVC) ≤
        (6400000000 * 320000 : ℝ) * M ^ 3 := by
      have hmul := mul_le_mul h16 hlogD hlogDnn (by positivity)
      calc (16 / u₀ ^ 2) * Real.log (4 / δVC)
          ≤ (6400000000 * M ^ 2) * (320000 * M) := hmul
        _ = (6400000000 * 320000 : ℝ) * M ^ 3 := by ring
    have hM3ge1 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have hTot : uniformConvergenceSampleSize (k + 1) u₀ δVC ≤
        (5 * 10 ^ 15 : ℝ) * M ^ 3 := by
      rw [hdef, mul_add]
      have hsum : (2 * 6400000000 * 200000 : ℝ) + (6400000000 * 320000 : ℝ) ≤ 5 * 10 ^ 15 := by
        norm_num
      have h1 : (16 / u₀ ^ 2) * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (10 / u₀)) +
          (16 / u₀ ^ 2) * Real.log (4 / δVC) ≤
          ((2 * 6400000000 * 200000 : ℝ) + (6400000000 * 320000 : ℝ)) * M ^ 3 := by
        linarith only [hTerm1, hTerm2]
      exact h1.trans (mul_le_mul_of_nonneg_right hsum (by positivity))
    have hnn : 0 ≤ uniformConvergenceSampleSize (k + 1) u₀ δVC := by
      rw [hdef]; positivity
    have hceil : (Nat.ceil (uniformConvergenceSampleSize (k + 1) u₀ δVC) : ℝ) ≤
        (5 * 10 ^ 15 : ℝ) * M ^ 3 + 1 :=
      (Nat.ceil_lt_add_one hnn).le.trans (by linarith only [hTot])
    push_cast
    have h2 : (2 : ℝ) ≤ (5 * 10 ^ 15 : ℝ) * M ^ 3 :=
      calc (2 : ℝ) ≤ 5 * 10 ^ 15 := by norm_num
        _ = (5 * 10 ^ 15 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (5 * 10 ^ 15 : ℝ) * M ^ 3 := mul_le_mul_of_nonneg_left hM3ge1 (by norm_num)
    have hadd :
        (5 * 10 ^ 15 : ℝ) * M ^ 3 + (5 * 10 ^ 15 : ℝ) * M ^ 3 = (10 ^ 16 : ℝ) * M ^ 3 := by ring
    linarith only [hceil, h2, hadd]
  unfold votingSampleSize
  dsimp only
  rw [Nat.cast_max]
  exact max_le hCh hVC

/-! ### Geometric decay helpers for `LayerSystem` -/

private theorem layer_card_le_pow_half {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ) {i j : Fin ℓ} (hij : i ≤ j) :
    ((L.layer j).card : ℝ) ≤ (1 / 2 : ℝ) ^ (j.val - i.val) * ((L.layer i).card : ℝ) := by
  have hAux : ∀ d : ℕ, ∀ (r : Fin ℓ), r.val = i.val + d →
      ((L.layer r).card : ℝ) ≤ (1 / 2 : ℝ) ^ d * ((L.layer i).card : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have heq : r = i := Fin.ext (by omega)
      subst heq; simp
    | succ m ih =>
      intro r hr
      have hprevLt : i.val + m < ℓ := by omega
      let rPrev : Fin ℓ := ⟨i.val + m, hprevLt⟩
      have hrEq : r = ⟨rPrev.val + 1, by dsimp [rPrev]; omega⟩ := Fin.ext (by dsimp [rPrev]; omega)
      have h1 : ((L.layer r).card : ℝ) ≤ (1 / 2 : ℝ) * ((L.layer rPrev).card : ℝ) := by
        rw [hrEq]
        exact L.decay rPrev (by dsimp [rPrev]; omega)
      have h2 := ih rPrev rfl
      calc ((L.layer r).card : ℝ)
          ≤ (1 / 2 : ℝ) * ((L.layer rPrev).card : ℝ) := h1
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ((L.layer i).card : ℝ)) := by linarith
        _ = (1 / 2 : ℝ) ^ (m + 1) * ((L.layer i).card : ℝ) := by rw [pow_succ']; ring
  exact hAux (j.val - i.val) j (by have : i.val ≤ j.val := hij; omega)

private theorem layer_card_anti {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ) {i j : Fin ℓ} (hij : i ≤ j) :
    ((L.layer j).card : ℝ) ≤ ((L.layer i).card : ℝ) := by
  have h1 := layer_card_le_pow_half L hij
  have hpow : (1 / 2 : ℝ) ^ (j.val - i.val) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) (L.layer i).card]

private theorem sum_pow_half_le_two (m : ℕ) :
    ∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ d ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hgeom : ∑ d ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ d =
        2 - (1 / 2 : ℝ) ^ m := by
      clear ih
      induction m with
      | zero => simp; norm_num
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr, pow_succ]
        ring
    rw [hgeom]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith

/-- Geometric tail sum bound `∑_{j ≥ f} |N_j| ≤ 2 |N_f|` under `L.decay`. -/
theorem sum_layer_card_ge_le {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ) (f : Fin ℓ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f ≤ j), ((L.layer j).card : ℝ) ≤
      2 * ((L.layer f).card : ℝ) := by
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f ≤ j), ((L.layer j).card : ℝ)
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f ≤ j),
          (1 / 2 : ℝ) ^ (j.val - f.val) * ((L.layer f).card : ℝ) :=
        Finset.sum_le_sum fun j hj =>
          layer_card_le_pow_half L (Finset.mem_filter.1 hj).2
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f ≤ j), (1 / 2 : ℝ) ^ (j.val - f.val)) *
          ((L.layer f).card : ℝ) := by rw [← Finset.sum_mul]
    _ ≤ (∑ d ∈ Finset.range ℓ, (1 / 2 : ℝ) ^ d) * ((L.layer f).card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hinj : Set.InjOn (fun j : Fin ℓ => j.val - f.val)
            ↑(Finset.univ.filter fun j : Fin ℓ => f ≤ j) := by
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : f.val ≤ j₁.val := (Finset.mem_filter.1 hj₁).2
          have h2 : f.val ≤ j₂.val := (Finset.mem_filter.1 hj₂).2
          exact Fin.ext (by omega)
        rw [← Finset.sum_image (f := fun d => (1 / 2 : ℝ) ^ d)
          (g := fun j : Fin ℓ => j.val - f.val)
          (fun a ha b hb h => hinj ha hb h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro d hd
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hd
        exact Finset.mem_range.2 (by omega)
    _ ≤ 2 * ((L.layer f).card : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_pow_half_le_two ℓ) (Nat.cast_nonneg _)

private theorem sum_layer_card_gt_le {n k ℓ : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ) (f : Fin ℓ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f < j), ((L.layer j).card : ℝ) ≤
      ((L.layer f).card : ℝ) := by
  have hge := sum_layer_card_ge_le L f
  have hsplit : Finset.univ.filter (fun j : Fin ℓ => f ≤ j) =
      insert f (Finset.univ.filter fun j : Fin ℓ => f < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
      fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
  have hnot : f ∉ Finset.univ.filter (fun j : Fin ℓ => f < j) := by simp
  rw [hsplit, Finset.sum_insert hnot] at hge
  linarith

/-! ### Chernoff and marginal probability bridges on `VotingSample` -/

private theorem pi_sum_ge_le_of_ten_mul_le {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ T : ℝ} (hμ0 : 0 ≤ μ) (hmean : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ)
    (h10 : 10 * μ ≤ T) (hT1 : 1 ≤ T) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | T ≤ ∑ i, score i (outcome i)}).toReal ≤
      (3 * μ / T) * Real.exp (-(T - 1)) := by
  classical
  rcases hμ0.eq_or_lt with rfl | hμpos
  · -- When `μ = 0`, every supported outcome has `score = 0`, so `∑ score = 0 < 1 ≤ T`.
    have hterm_nn : ∀ i a, 0 ≤ (p i a).toReal * score i a := by
      intro i a
      by_cases hsup : a ∈ (p i).support
      · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a hsup).1
      · have hp0 : p i a = 0 := by simpa [PMF.mem_support_iff] using hsup
        simp [hp0]
    have hsum0 : ∑ i, ∑ a, (p i a).toReal * score i a = 0 :=
      le_antisymm hmean (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hterm_nn i a)
    have hdisj : ∀ outcome ∈ (Cslib.Probability.PMF.pi p).support,
        ¬ T ≤ ∑ i, score i (outcome i) := by
      intro outcome hout hge
      have hmem : ∀ i, outcome i ∈ (p i).support :=
        (Cslib.Probability.PMF.mem_support_pi_iff p outcome).1 hout
      have hzero : ∀ i, score i (outcome i) = 0 := by
        intro i
        have hi0 : ∑ a, (p i a).toReal * score i a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            Finset.sum_nonneg fun a _ => hterm_nn j a).1 hsum0 i (Finset.mem_univ i)
        have ha0 : (p i (outcome i)).toReal * score i (outcome i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm_nn i a).1 hi0 (outcome i)
            (Finset.mem_univ _)
        have hppos : 0 < (p i (outcome i)).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (hmem i)) (PMF.apply_ne_top _ _)
        exact (mul_eq_zero.1 ha0).resolve_left hppos.ne'
      have htot0 : ∑ i, score i (outcome i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
      linarith
    have hmeas0 : (Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | T ≤ ∑ i, score i (outcome i)} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.2 fun outcome => ?_
      by_cases hmem : outcome ∈ {o | T ≤ ∑ i, score i (o i)}
      · have hnsup : outcome ∉ (Cslib.Probability.PMF.pi p).support :=
          fun hs => hdisj outcome hs hmem
        have hp0 : Cslib.Probability.PMF.pi p outcome = 0 := by
          simpa [PMF.mem_support_iff] using hnsup
        rw [Set.indicator_of_mem hmem, hp0]
      · rw [Set.indicator_of_notMem hmem]
    simp [hmeas0]
  · set r : ℝ := T / μ
    have hr10 : 10 ≤ r := by rw [le_div_iff₀ hμpos]; linarith
    have hr1 : 1 ≤ r := by linarith
    have hrpos : 0 < r := by linarith
    have hlog2 : 2 < Real.log r := by
      have hexp2 : Real.exp 2 < 10 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [he2]; nlinarith
      have h10log : 2 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp2
      exact lt_of_lt_of_le h10log (Real.log_le_log (by norm_num) hr10)
    have hCh := Cslib.Probability.PMF.pi_sum_ge_le_exp p score hscore
      (Real.log_nonneg hr1) T
    refine hCh.trans ?_
    have hexpLog : Real.exp (Real.log r) = r := Real.exp_log hrpos
    have hμr : μ * r = T := mul_div_cancel₀ T hμpos.ne'
    have hexpStep : -Real.log r * T + (∑ i, ∑ a, (p i a).toReal * score i a) * (r - 1) ≤
        (1 - Real.log r) + (-(T - 1)) := by
      have h1 : (∑ i, ∑ a, (p i a).toReal * score i a) * (r - 1) ≤ μ * (r - 1) :=
        mul_le_mul_of_nonneg_right hmean (by linarith)
      have h2 : -Real.log r * T + μ * (r - 1) = T * (1 - Real.log r) - μ := by
        calc -Real.log r * T + μ * (r - 1)
            = -Real.log r * T + (μ * r - μ) := by ring
          _ = -Real.log r * T + (T - μ) := by rw [hμr]
          _ = T * (1 - Real.log r) - μ := by ring
      have h3 : (T - 1) * (1 - Real.log r) ≤ (T - 1) * (-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    calc Real.exp (-Real.log r * T +
            (∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp (Real.log r) - 1))
        = Real.exp (-Real.log r * T +
            (∑ i, ∑ a, (p i a).toReal * score i a) * (r - 1)) := by rw [hexpLog]
      _ ≤ Real.exp ((1 - Real.log r) + (-(T - 1))) := Real.exp_le_exp.2 hexpStep
      _ = Real.exp (1 - Real.log r) * Real.exp (-(T - 1)) := Real.exp_add _ _
      _ = (Real.exp 1 * μ / T) * Real.exp (-(T - 1)) := by
          rw [Real.exp_sub, Real.exp_log hrpos]
          simp only [r]; field_simp
      _ ≤ (3 * μ / T) * Real.exp (-(T - 1)) := by
          have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
          have hfac : Real.exp 1 * μ / T ≤ 3 * μ / T := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            exact mul_le_mul_of_nonneg_right he3 hμpos.le
          exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-- Lift a coordinatewise score Chernoff bound on `Fin ℓ × Fin t` to `VotingSample L t`. -/
private theorem card_filter_votingSample_le_of_score_bound {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (score : ∀ jp : Fin ℓ × Fin t, {q : Fin n // q ∈ L.layer jp.1} → ℝ)
    (hscore : ∀ jp q, score jp q ∈ Set.Icc 0 1)
    {μ T : ℝ} (hμ0 : 0 ≤ μ)
    (hmean : ∑ jp : Fin ℓ × Fin t,
      (∑ q : {q : Fin n // q ∈ L.layer jp.1}, score jp q) / ((L.layer jp.1).card : ℝ) ≤ μ)
    (h10 : 10 * μ ≤ T) (hT1 : 1 ≤ T)
    [hDec : DecidableRel (α := ℝ) (· ≤ ·)] :
    ((Finset.univ.filter fun ω : VotingSample L t =>
      T ≤ ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2)).card : ℝ) ≤
      (3 * μ / T) * Real.exp (-(T - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
  classical
  obtain rfl : hDec = fun a b => Classical.propDecidable (a ≤ b) := Subsingleton.elim _ _
  let Dom (jp : Fin ℓ × Fin t) := {q : Fin n // q ∈ L.layer jp.1}
  have hNe : ∀ jp : Fin ℓ × Fin t, Nonempty (Dom jp) :=
    fun jp => ⟨⟨(L.nonempty jp.1).choose, (L.nonempty jp.1).choose_spec⟩⟩
  let _ : ∀ jp, Nonempty (Dom jp) := hNe
  let e : VotingSample L t ≃ ∀ jp : Fin ℓ × Fin t, Dom jp :=
    { toFun := fun ω jp => ω jp.1 jp.2
      invFun := fun η j p => η (j, p)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let p (jp : Fin ℓ × Fin t) : PMF (Dom jp) := Cslib.Probability.PMF.uniformOfFintype (Dom jp)
  have hmean' : ∑ jp : Fin ℓ × Fin t, ∑ q : Dom jp, (p jp q).toReal * score jp q ≤ μ := by
    refine le_trans ?_ hmean
    refine le_of_eq (Finset.sum_congr rfl fun jp _ => ?_)
    have hcard : (Fintype.card (Dom jp) : ℝ) = ((L.layer jp.1).card : ℝ) := by
      simp [Dom, Fintype.card_coe]
    have hval : ∀ q : Dom jp, (p jp q).toReal = ((L.layer jp.1).card : ℝ)⁻¹ := by
      intro q
      simp [p, Cslib.Probability.PMF.uniformOfFintype_apply, hcard]
    simp_rw [hval, ← Finset.mul_sum, inv_mul_eq_div]
    rfl
  have hCh := pi_sum_ge_le_of_ten_mul_le p score (fun jp q _ => hscore jp q) hμ0 hmean' h10 hT1
  rw [show Cslib.Probability.PMF.pi p =
      Cslib.Probability.PMF.uniformOfFintype (∀ jp : Fin ℓ × Fin t, Dom jp) from
    Cslib.Probability.PMF.pi_uniformOfFintype] at hCh
  have hcardPi := Cslib.Probability.PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
    (α := ∀ jp : Fin ℓ × Fin t, Dom jp)
    (P := fun η => T ≤ ∑ jp : Fin ℓ × Fin t, score jp (η jp)) hCh
  have hbij : (Finset.univ.filter fun ω : VotingSample L t =>
      T ≤ ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2)).card =
      (Finset.univ.filter fun η : ∀ jp : Fin ℓ × Fin t, Dom jp =>
        T ≤ ∑ jp : Fin ℓ × Fin t, score jp (η jp)).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro ω hω; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hω).2⟩
    · intro η hη
      exact ⟨e.symm η, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hη).2⟩, rfl⟩
  rw [hbij, Fintype.card_congr e]
  linarith

/-- Lift a single-layer probability bound on `Fin t → {q // q ∈ L.layer i}` to
`VotingSample L t`. -/
theorem card_filter_votingSample_eval_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (i : Fin ℓ) (P : (Fin t → {q : Fin n // q ∈ L.layer i}) → Prop) {δ : ℝ}
    [hDec : DecidablePred P]
    (hP : ((Finset.univ.filter P).card : ℝ) ≤
      δ * (Fintype.card (Fin t → {q : Fin n // q ∈ L.layer i}) : ℝ)) :
    ((Finset.univ.filter fun ω : VotingSample L t => P (ω i)).card : ℝ) ≤
      δ * (Fintype.card (VotingSample L t) : ℝ) := by
  classical
  obtain rfl : hDec = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let Dom (j : Fin ℓ) := Fin t → {q : Fin n // q ∈ L.layer j}
  let Rest := ∀ j : {j : Fin ℓ // j ≠ i}, Dom j.1
  let e : VotingSample L t ≃ Dom i × Rest :=
    { toFun := fun ω => (ω i, fun j => ω j.1)
      invFun := fun pr j => if hj : j = i then hj ▸ pr.1 else pr.2 ⟨j, hj⟩
      left_inv := fun ω => by
        funext j
        dsimp only
        split_ifs with hj
        · subst hj; rfl
        · rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
  have he1 : ∀ ω : VotingSample L t, (e ω).1 = ω i := fun _ => rfl
  have hcard : (Finset.univ.filter fun ω : VotingSample L t => P (ω i)).card =
      (Finset.univ.filter P).card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro ω hω
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [he1]; exact (Finset.mem_filter.1 hω).2
    · intro pr hpr
      refine ⟨e.symm pr, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply pr⟩
      have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hpr).1).2
      have h2 : (e.symm pr) i = pr.1 := by
        have := he1 (e.symm pr); rw [e.apply_symm_apply] at this; exact this.symm
      rw [h2]; exact h1
  have htot : (Fintype.card (VotingSample L t) : ℝ) =
      (Fintype.card (Dom i) : ℝ) * (Fintype.card Rest : ℝ) := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  rw [hcard, Nat.cast_mul, htot]
  calc ((Finset.univ.filter P).card : ℝ) * (Fintype.card Rest : ℝ)
      ≤ (δ * (Fintype.card (Dom i) : ℝ)) * (Fintype.card Rest : ℝ) :=
        mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)
    _ = δ * ((Fintype.card (Dom i) : ℝ) * (Fintype.card Rest : ℝ)) := by ring

/-! ### Deterministic lower bound and Claim (`main.tex:1307–1355`) -/

/-- Whenever `x ≠ xStar` in `L.subspace (ℓ - 1)`, there exists a smallest layer `f : Fin ℓ` such
that `x - xStar` is not orthogonal to `L.subspace f`. -/
theorem exists_first_nonOrthogonal {n k ℓ : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    {x xStar : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ L.subspace ⟨ℓ - 1, by omega⟩) (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    (hne : x ≠ xStar) :
    ∃ f : Fin ℓ,
      (∃ v ∈ L.subspace f, ⟪x - xStar, v⟫_ℝ ≠ 0) ∧
      ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪x - xStar, v⟫_ℝ = 0 := by
  classical
  have hEx : ∃ m : ℕ, ∃ hm : m < ℓ, ∃ v ∈ L.subspace ⟨m, hm⟩, ⟪x - xStar, v⟫_ℝ ≠ 0 := by
    refine ⟨ℓ - 1, by omega, x - xStar, Submodule.sub_mem _ hx hxStar, ?_⟩
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  let m := Nat.find hEx
  obtain ⟨hm, hnon⟩ := Nat.find_spec hEx
  refine ⟨⟨m, hm⟩, hnon, fun i hi v hv => ?_⟩
  by_contra hnz
  exact Nat.find_min hEx hi ⟨i.isLt, v, hv, hnz⟩

/-- **Core deterministic inequality (`main.tex:1336–1354`)**: if `ω` is `τ`-good with
`τ < δ₀ / 100`, `x` minimizes `gammaTotal`, and `f` is the first layer where `x - xStar` is not
orthogonal to `L.subspace f`, then `0.99 * δ₀ * n_f ≤ 2 * γ_f(W_f) + ∑_{r > f} γ_r(W_r)`. -/
theorem voting_deterministic_lower_bound {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin k)) (ht : 0 < t)
    (hτ : τ < δ₀ / 100) (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    {ω : VotingSample L t} (hgood : AllTauGood L τ t ω) (hmin : IsVotingMinimizer L hℓ a t ω x)
    {f : Fin ℓ}
    (hfNon : ∃ v ∈ L.subspace f, ⟪x - xStar, v⟫_ℝ ≠ 0)
    (hfPrev : ∀ i : Fin ℓ, i < f → ∀ v ∈ L.subspace i, ⟪x - xStar, v⟫_ℝ = 0) :
    let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
    0.99 * δ₀ * ((L.layer f).card : ℝ) ≤
      2 * gammaSet L t ω f (W f) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r) := by
  classical
  intro W
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  -- On layers `i < f`, `x` and `xStar` agree on every `u q`, so `gammaLayer` coincides.
  have hEqPrev : ∀ i : Fin ℓ, i < f → gammaLayer L a t ω x i = gammaLayer L a t ω xStar i := by
    intro i hi
    simp only [gammaLayer]
    have hfeq : (Finset.univ.filter fun p : Fin t => ⟪x, u (ω i p).1⟫_ℝ ≠ a (ω i p).1) =
        Finset.univ.filter fun p : Fin t => ⟪xStar, u (ω i p).1⟫_ℝ ≠ a (ω i p).1 := by
      ext p
      have hmem : u (ω i p).1 ∈ L.subspace i := L.mem_subspace i (ω i p).1 (ω i p).2
      have h0 : ⟪x - xStar, u (ω i p).1⟫_ℝ = 0 := hfPrev i hi _ hmem
      rw [inner_sub_left, sub_eq_zero] at h0
      simp [h0]
    rw [hfeq]
  -- At layer `f`, `T_x = L.subspace f ⊓ (span {x - xStar})ᗮ` is a proper subspace containing
  -- `L.subspace (f - 1)`, so fullness bounds `|N_x| ≤ (1 - δ₀) n_f`.
  let T_x : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    L.subspace f ⊓ (Submodule.span ℝ ({x - xStar} : Set _))ᗮ
  have hTxLt : T_x < L.subspace f := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    obtain ⟨v, hvF, hvNz⟩ := hfNon
    have hvMem : v ∈ (Submodule.span ℝ ({x - xStar} : Set _))ᗮ := by
      have : v ∈ T_x := heq.symm ▸ hvF
      exact this.2
    have h0 := (Submodule.mem_orthogonal' _ _).1 hvMem (x - xStar) (Submodule.subset_span rfl)
    rw [real_inner_comm] at h0
    exact hvNz h0
  have hTxPrev : ∀ hf0 : 0 < f.val, L.subspace ⟨f.val - 1, by omega⟩ ≤ T_x := by
    intro hf0 v hv
    refine ⟨L.subspace_mono (show (⟨f.val - 1, by omega⟩ : Fin ℓ) ≤ f by
      change f.val - 1 ≤ f.val; omega) hv, ?_⟩
    change v ∈ (Submodule.span ℝ ({x - xStar} : Set _))ᗮ
    rw [Submodule.mem_orthogonal']
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [real_inner_smul_right, real_inner_comm,
      hfPrev ⟨f.val - 1, by omega⟩ (show (⟨f.val - 1, by omega⟩ : Fin ℓ) < f by
        change f.val - 1 < f.val; omega) v hv, mul_zero]
  have hFull := L.full f T_x hTxLt hTxPrev
  let N_x : Finset (Fin n) := (L.layer f).filter fun q => ⟪x, u q⟫_ℝ = ⟪xStar, u q⟫_ℝ
  have hNxSet : ({q : Fin n | q ∈ L.layer f ∧ u q ∈ T_x} : Set (Fin n)) = (N_x : Set (Fin n)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, N_x, Finset.mem_filter, T_x, Submodule.mem_inf,
      Submodule.mem_orthogonal']
    constructor
    · rintro ⟨hq, _, horth⟩
      refine ⟨hq, ?_⟩
      have h0 := horth (x - xStar) (Submodule.subset_span rfl)
      rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
      exact h0
    · rintro ⟨hq, heq⟩
      refine ⟨hq, L.mem_subspace f q hq, fun z hz => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [real_inner_smul_right, real_inner_comm, inner_sub_left, heq, sub_self, mul_zero]
  have hNxCard : (N_x.card : ℝ) ≤ (1 - δ₀) * ((L.layer f).card : ℝ) := by
    rw [hNxSet, Set.ncard_coe_finset] at hFull
    exact hFull
  -- By `τ`-goodness on layer `f` applied to affine subspace `T_x.toAffineSubspace`,
  -- `γ_f(N_x) ≤ |N_x| + τ n_f`.
  have hTauF := (isTauGoodLayer_iff.1 (hgood f)) T_x.toAffineSubspace
  have hTauSet1 : ({q : Fin n | q ∈ L.layer f ∧ u q ∈ T_x.toAffineSubspace} : Set (Fin n)).ncard =
      N_x.card := by
    have : ({q : Fin n | q ∈ L.layer f ∧ u q ∈ T_x.toAffineSubspace} : Set (Fin n)) =
        (N_x : Set (Fin n)) := by
      simpa using hNxSet
    rw [this, Set.ncard_coe_finset]
  have hTauSet2 : ({p : Fin t | u (ω f p).1 ∈ T_x.toAffineSubspace} : Set (Fin t)).ncard =
      (Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext p
    have hmem : (ω f p).1 ∈ L.layer f := (ω f p).2
    have hiff : u (ω f p).1 ∈ T_x ↔ (ω f p).1 ∈ N_x := by
      have := Set.ext_iff.1 hNxSet (ω f p).1
      simpa [hmem] using this
    simpa [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter] using hiff
  rw [hTauSet1, hTauSet2] at hTauF
  have hNfPos : (0 : ℝ) < ((L.layer f).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty f))
  have hGamNx : gammaSet L t ω f N_x ≤ (N_x.card : ℝ) + τ * ((L.layer f).card : ℝ) := by
    have h1 := (abs_sub_le_iff.1 hTauF).2
    have h2 := mul_le_mul_of_nonneg_right h1 hNfPos.le
    rw [sub_mul, div_mul_cancel₀ _ hNfPos.ne'] at h2
    have h3 : gammaSet L t ω f N_x =
        ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card : ℝ) / (t : ℝ) *
          ((L.layer f).card : ℝ) := by
      simp only [gammaSet]; ring
    linarith
  -- Every sample `p : Fin t` with `ω f p ∉ N_x` and `ω f p ∉ W f` is an error for `x`.
  have hErrSub : Finset.univ.filter (fun p : Fin t => (ω f p).1 ∉ N_x ∧ (ω f p).1 ∉ W f) ⊆
      Finset.univ.filter (fun p : Fin t => ⟪x, u (ω f p).1⟫_ℝ ≠ a (ω f p).1) := by
    intro p hp
    obtain ⟨_, hnotNx, hnotW⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hne : ⟪x, u (ω f p).1⟫_ℝ ≠ ⟪xStar, u (ω f p).1⟫_ℝ := fun h =>
      hnotNx (Finset.mem_filter.2 ⟨(ω f p).2, h⟩)
    have heq : ⟪xStar, u (ω f p).1⟫_ℝ = a (ω f p).1 := by
      by_contra h
      exact hnotW (Finset.mem_filter.2 ⟨(ω f p).2, h⟩)
    rw [← heq]; exact hne
  have hCompl : t ≤ (Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card +
      (Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ W f).card +
      (Finset.univ.filter fun p : Fin t => (ω f p).1 ∉ N_x ∧ (ω f p).1 ∉ W f).card := by
    have hcov : (Finset.univ : Finset (Fin t)) ⊆
        (Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x) ∪
          ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ W f) ∪
            (Finset.univ.filter fun p : Fin t => (ω f p).1 ∉ N_x ∧ (ω f p).1 ∉ W f)) := by
      intro p _
      by_cases h1 : (ω f p).1 ∈ N_x
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      · by_cases h2 : (ω f p).1 ∈ W f
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    simpa [Finset.card_univ, Fintype.card_fin, add_assoc] using hcard
  have hGamXge : ((L.layer f).card : ℝ) - gammaSet L t ω f N_x - gammaSet L t ω f (W f) ≤
      gammaLayer L a t ω x f := by
    have hcardR : (t : ℝ) -
        ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card : ℝ) -
        ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ W f).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin t => ⟪x, u (ω f p).1⟫_ℝ ≠ a (ω f p).1).card : ℝ) := by
      have h1 : (t : ℝ) ≤
          ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card : ℝ) +
          ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ W f).card : ℝ) +
          ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∉ N_x ∧ (ω f p).1 ∉ W f).card : ℝ) := by
        exact_mod_cast hCompl
      have h2 : ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∉ N_x ∧ (ω f p).1 ∉ W f).card : ℝ) ≤
          ((Finset.univ.filter fun p : Fin t => ⟪x, u (ω f p).1⟫_ℝ ≠ a (ω f p).1).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hErrSub)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcardR (div_nonneg hNfPos.le htpos.le)
    have hLhs : ((t : ℝ) -
        ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ N_x).card : ℝ) -
        ((Finset.univ.filter fun p : Fin t => (ω f p).1 ∈ W f).card : ℝ)) *
        (((L.layer f).card : ℝ) / (t : ℝ)) =
        ((L.layer f).card : ℝ) - gammaSet L t ω f N_x - gammaSet L t ω f (W f) := by
      simp only [gammaSet]; field_simp
    have hRhs : ((Finset.univ.filter fun p : Fin t =>
        ⟪x, u (ω f p).1⟫_ℝ ≠ a (ω f p).1).card : ℝ) *
        (((L.layer f).card : ℝ) / (t : ℝ)) = gammaLayer L a t ω x f := by
      simp only [gammaLayer]; ring
    linarith
  -- Compare `gammaTotal x ≤ gammaTotal xStar`, canceling `i < f`.
  have hMinLe : gammaTotal L a t ω x ≤ gammaTotal L a t ω xStar := hmin.2 xStar hxStar
  have hSplit : ∀ y : EuclideanSpace ℝ (Fin k),
      gammaTotal L a t ω y =
        (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω y i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω y i := by
    intro y
    rw [gammaTotal, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => i < f)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hSplit x, hSplit xStar] at hMinLe
  have hSumPrevEq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω x i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i < f), gammaLayer L a t ω xStar i :=
    Finset.sum_congr rfl fun i hi => hEqPrev i (Finset.mem_filter.1 hi).2
  have hGeLe : gammaLayer L a t ω x f ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω xStar i := by
    have hSingle : gammaLayer L a t ω x f ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => f ≤ i), gammaLayer L a t ω x i :=
      Finset.single_le_sum (fun i _ => by simp only [gammaLayer]; positivity)
        (Finset.mem_filter.2 ⟨Finset.mem_univ f, le_rfl⟩)
    linarith
  have hStarEq : ∀ j : Fin ℓ, gammaLayer L a t ω xStar j = gammaSet L t ω j (W j) := by
    intro j
    simp only [gammaLayer, gammaSet, W]
    have hfeq : (Finset.univ.filter fun p : Fin t => ⟪xStar, u (ω j p).1⟫_ℝ ≠ a (ω j p).1) =
        Finset.univ.filter fun p : Fin t =>
          (ω j p).1 ∈ (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q := by
      ext p; simp
    rw [hfeq]
  have hSplitGe : Finset.univ.filter (fun i : Fin ℓ => f ≤ i) =
      insert f (Finset.univ.filter fun i : Fin ℓ => f < i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
      fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
  have hnotF : f ∉ Finset.univ.filter (fun i : Fin ℓ => f < i) := by simp
  rw [hSplitGe, Finset.sum_insert hnotF] at hGeLe
  simp_rw [hStarEq] at hGeLe
  nlinarith

/-- **Claim (`main.tex:1332–1355`)**: under `AllTauGood`, `τ < δ₀ / 100`, and `2 k δ₀ ≤ 1/2`, if
`γ_i(W_i) ≤ 0.1 δ₀ n_i` for every layer `i`, then every voting minimizer `x` equals `xStar`. -/
theorem voting_eq_target_of_gamma_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin k)) (ht : 0 < t)
    (hδ₀ : 0 < δ₀) (hτ : τ < δ₀ / 100)
    (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    {ω : VotingSample L t} (hgood : AllTauGood L τ t ω) (hmin : IsVotingMinimizer L hℓ a t ω x)
    (hgam : ∀ i : Fin ℓ,
      gammaSet L t ω i ((L.layer i).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q) ≤
        0.1 * δ₀ * ((L.layer i).card : ℝ)) :
    x = xStar := by
  by_contra hne
  obtain ⟨f, hfNon, hfPrev⟩ := exists_first_nonOrthogonal L hℓ hmin.1 hxStar hne
  have hDet := voting_deterministic_lower_bound L hℓ a xStar x ht hτ hxStar hgood hmin hfNon hfPrev
  dsimp only at hDet
  have hRest :
      ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r),
        gammaSet L t ω r ((L.layer r).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q) ≤
      0.1 * δ₀ * ((L.layer f).card : ℝ) := by
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r),
            gammaSet L t ω r ((L.layer r).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q)
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r),
            (0.1 * δ₀ * ((L.layer r).card : ℝ)) := Finset.sum_le_sum fun r _ => hgam r
      _ = 0.1 * δ₀ *
            ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), ((L.layer r).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 0.1 * δ₀ * ((L.layer f).card : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_layer_card_gt_le L f) (by positivity)
  have hF := hgam f
  have hNfPos : (0 : ℝ) < ((L.layer f).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty f))
  nlinarith [mul_pos hδ₀ hNfPos]

/-! ### Chernoff tail bounds for single layer and weighted tail layers -/

/-- Single-layer Chernoff bound for `γ_i(W_i) > 0.1 * δ₀ * n_i` when `OPT < 0.01 * δ₀ * n_i`. -/
theorem prob_single_layer_gamma_gt_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k))
    (hδ₀ : 0 < δ₀) (hT1 : 1 ≤ 0.1 * δ₀ * (t : ℝ)) (i : Fin ℓ)
    (hSmall : (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer i).card : ℝ))
    [hDecEq : DecidableEq ℝ] [hDecLt : DecidableRel (α := ℝ) (· < ·)] :
    let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
    ((Finset.univ.filter fun ω : VotingSample L t =>
      0.1 * δ₀ * ((L.layer i).card : ℝ) < gammaSet L t ω i (W i)).card : ℝ) ≤
      (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer i).card : ℝ))) *
        Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
  classical
  obtain rfl : hDecEq = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hDecLt = fun a b => Classical.propDecidable (a < b) := Subsingleton.elim _ _
  intro W
  have htpos : (0 : ℝ) < (t : ℝ) := by nlinarith
  have hNiPos : (0 : ℝ) < ((L.layer i).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty i))
  let score : ∀ jp : Fin ℓ × Fin t, {q : Fin n // q ∈ L.layer jp.1} → ℝ :=
    fun jp q => if jp.1 = i ∧ q.1 ∈ W i then 1 else 0
  have hscore : ∀ jp q, score jp q ∈ Set.Icc 0 1 := by
    intro jp q; simp only [score]; split_ifs <;> simp
  let μ : ℝ := ((betaTotal L a xStar : ℝ) / ((L.layer i).card : ℝ)) * (t : ℝ)
  have hμ0 : 0 ≤ μ := by positivity
  have hmean : ∑ jp : Fin ℓ × Fin t,
      (∑ q : {q : Fin n // q ∈ L.layer jp.1}, score jp q) / ((L.layer jp.1).card : ℝ) ≤ μ := by
    rw [Fintype.sum_prod_type]
    have hOther : ∀ j : Fin ℓ, j ≠ i →
        ∑ p : Fin t, (∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q) / ((L.layer j).card : ℝ) =
          0 := by
      intro j hne
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : ∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [score, hne]
      rw [h0, zero_div]
    rw [Finset.sum_eq_single i (fun j _ hne => hOther j hne)
      (fun h => absurd (Finset.mem_univ i) h)]
    have hWi : ∀ p : Fin t,
        (∑ q : {q : Fin n // q ∈ L.layer i}, score (i, p) q) = ((W i).card : ℝ) := by
      intro p
      have hsum : ∑ q : {q : Fin n // q ∈ L.layer i}, score (i, p) q =
          ((Finset.univ.filter fun q : {q : Fin n // q ∈ L.layer i} => q.1 ∈ W i).card : ℝ) := by
        simp [score, Finset.sum_boole]
      rw [hsum]
      congr 1
      refine Finset.card_bij (fun q _ => q.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro q hq; exact (Finset.mem_filter.1 hq).2
      · intro q hq
        exact ⟨⟨q, (Finset.mem_filter.1 hq).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    simp_rw [hWi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hWle : ((W i).card : ℝ) ≤ (betaTotal L a xStar : ℝ) := by
      have h1 : betaLayer L a xStar i ≤ betaTotal L a xStar :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast h1
    calc (t : ℝ) * (((W i).card : ℝ) / ((L.layer i).card : ℝ))
        = (((W i).card : ℝ) / ((L.layer i).card : ℝ)) * (t : ℝ) := by ring
      _ ≤ ((betaTotal L a xStar : ℝ) / ((L.layer i).card : ℝ)) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWle hNiPos.le) htpos.le
  have h10 : 10 * μ ≤ 0.1 * δ₀ * (t : ℝ) := by
    have hdiv : (betaTotal L a xStar : ℝ) / ((L.layer i).card : ℝ) < 0.01 * δ₀ :=
      (div_lt_iff₀ hNiPos).2 hSmall
    have : 10 * ((betaTotal L a xStar : ℝ) / ((L.layer i).card : ℝ)) ≤ 0.1 * δ₀ := by linarith
    calc 10 * μ = (10 * ((betaTotal L a xStar : ℝ) / ((L.layer i).card : ℝ))) * (t : ℝ) := by
          simp only [μ]; ring
      _ ≤ (0.1 * δ₀) * (t : ℝ) := mul_le_mul_of_nonneg_right this htpos.le
      _ = 0.1 * δ₀ * (t : ℝ) := by ring
  have hCh := card_filter_votingSample_le_of_score_bound L score hscore hμ0 hmean h10 hT1
  have hSub : (Finset.univ.filter fun ω : VotingSample L t =>
      0.1 * δ₀ * ((L.layer i).card : ℝ) < gammaSet L t ω i (W i)) ⊆
      Finset.univ.filter fun ω : VotingSample L t =>
        0.1 * δ₀ * (t : ℝ) ≤ ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2) := by
    intro ω hω
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hgt := (Finset.mem_filter.1 hω).2
    have hSumEq : ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2) =
        ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ W i).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i
        (fun j _ hne => Finset.sum_eq_zero fun p _ => by simp [score, hne])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [score, Finset.sum_boole]
    rw [hSumEq]
    simp only [gammaSet] at hgt
    rw [lt_div_iff₀ htpos] at hgt
    have hmul : 0.1 * δ₀ * (t : ℝ) * ((L.layer i).card : ℝ) <
        ((Finset.univ.filter fun p : Fin t => (ω i p).1 ∈ W i).card : ℝ) *
          ((L.layer i).card : ℝ) := by linarith
    exact (lt_of_mul_lt_mul_right hmul hNiPos.le).le
  have hCoeff : 3 * μ / (0.1 * δ₀ * (t : ℝ)) =
      30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer i).card : ℝ)) := by
    simp only [μ]
    field_simp
    ring
  rw [hCoeff] at hCh
  exact (Nat.cast_le.2 (Finset.card_le_card hSub)).trans hCh

/-- Weighted multi-layer Chernoff bound (repairing `main.tex:1437–1451`) for
`∑_{r > f} γ_r(W_r) ≥ 0.7 * δ₀ * n_f` when `OPT < 0.01 * δ₀ * n_f`. -/
theorem prob_tail_layers_gamma_ge_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ} (L : LayerSystem u δ₀ ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k))
    (hδ₀ : 0 < δ₀) (hT1 : 1 ≤ 0.1 * δ₀ * (t : ℝ)) (f : Fin ℓ)
    (hSmall : (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer f).card : ℝ))
    [hDecEq : DecidableEq ℝ] [hDecLe : DecidableRel (α := ℝ) (· ≤ ·)] :
    let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
    ((Finset.univ.filter fun ω : VotingSample L t =>
      0.7 * δ₀ * ((L.layer f).card : ℝ) ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r)).card : ℝ) ≤
      (5 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) *
        Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) * (Fintype.card (VotingSample L t) : ℝ) := by
  classical
  obtain rfl : hDecEq = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hDecLe = fun a b => Classical.propDecidable (a ≤ b) := Subsingleton.elim _ _
  intro W
  have htpos : (0 : ℝ) < (t : ℝ) := by nlinarith
  have hNfPos : (0 : ℝ) < ((L.layer f).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty f))
  by_cases hNext : f.val + 1 < ℓ
  · let f1 : Fin ℓ := ⟨f.val + 1, hNext⟩
    have hNf1Pos : (0 : ℝ) < ((L.layer f1).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty f1))
    let score : ∀ jp : Fin ℓ × Fin t, {q : Fin n // q ∈ L.layer jp.1} → ℝ :=
      fun jp q =>
        if f < jp.1 ∧ q.1 ∈ W jp.1 then ((L.layer jp.1).card : ℝ) / ((L.layer f1).card : ℝ) else 0
    have hscore : ∀ jp q, score jp q ∈ Set.Icc 0 1 := by
      intro jp q
      simp only [score]
      split_ifs with hcond
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hNf1Pos]
        exact layer_card_anti L (show f1 ≤ jp.1 by
          change f.val + 1 ≤ jp.1.val; have : f.val < jp.1.val := hcond.1; omega)
      · simp
    let μ : ℝ := ((betaTotal L a xStar : ℝ) / ((L.layer f1).card : ℝ)) * (t : ℝ)
    let T : ℝ := 0.7 * δ₀ * (((L.layer f).card : ℝ) / ((L.layer f1).card : ℝ)) * (t : ℝ)
    have hμ0 : 0 ≤ μ := by positivity
    have hmean : ∑ jp : Fin ℓ × Fin t,
        (∑ q : {q : Fin n // q ∈ L.layer jp.1}, score jp q) / ((L.layer jp.1).card : ℝ) ≤ μ := by
      rw [Fintype.sum_prod_type]
      have hTerm : ∀ j : Fin ℓ,
          ∑ p : Fin t,
            (∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q) / ((L.layer j).card : ℝ) =
            if f < j then (t : ℝ) * ((W j).card : ℝ) / ((L.layer f1).card : ℝ) else 0 := by
        intro j
        split_ifs with hlt
        · have hEach : ∀ p : Fin t,
              (∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q) / ((L.layer j).card : ℝ) =
                ((W j).card : ℝ) / ((L.layer f1).card : ℝ) := by
            intro p
            have hNjNe : ((L.layer j).card : ℝ) ≠ 0 :=
              (Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty j))).ne'
            have hsum : ∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q =
                ((Finset.univ.filter fun q : {q : Fin n // q ∈ L.layer j} => q.1 ∈ W j).card : ℝ) *
                  (((L.layer j).card : ℝ) / ((L.layer f1).card : ℝ)) := by
              simp [score, hlt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            have hcardW :
                (Finset.univ.filter fun q : {q : Fin n // q ∈ L.layer j} => q.1 ∈ W j).card =
                (W j).card := by
              refine Finset.card_bij (fun q _ => q.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro q hq; exact (Finset.mem_filter.1 hq).2
              · intro q hq
                exact ⟨⟨q, (Finset.mem_filter.1 hq).1⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
            rw [hsum, hcardW]
            field_simp
          simp_rw [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc]
        · refine Finset.sum_eq_zero fun p _ => ?_
          have h0 : ∑ q : {q : Fin n // q ∈ L.layer j}, score (j, p) q = 0 :=
            Finset.sum_eq_zero fun q _ => by simp [score, hlt]
          rw [h0, zero_div]
      simp_rw [hTerm, ← Finset.sum_filter]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => f < j),
              (t : ℝ) * ((W j).card : ℝ) / ((L.layer f1).card : ℝ)
          ≤ ∑ j : Fin ℓ, (t : ℝ) * ((W j).card : ℝ) / ((L.layer f1).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = (∑ j : Fin ℓ, ((W j).card : ℝ)) / ((L.layer f1).card : ℝ) * (t : ℝ) := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = μ := by
            simp only [μ, betaTotal, Nat.cast_sum, betaLayer, W]
    have hRatioGe2 : 2 ≤ ((L.layer f).card : ℝ) / ((L.layer f1).card : ℝ) := by
      rw [le_div_iff₀ hNf1Pos]
      have h1 := layer_card_le_pow_half L (show f ≤ f1 by change f.val ≤ f.val + 1; omega)
      have hsub : f1.val - f.val = 1 := by simp [f1]
      rw [hsub, pow_one] at h1
      linarith
    have hTge : 0.1 * δ₀ * (t : ℝ) ≤ T := by
      simp only [T]
      nlinarith [mul_pos hδ₀ htpos]
    have hT1' : 1 ≤ T := hT1.trans hTge
    have h10 : 10 * μ ≤ T := by
      have : 10 * (betaTotal L a xStar : ℝ) ≤ 0.7 * δ₀ * ((L.layer f).card : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right this hNf1Pos.le
      have hmul := mul_le_mul_of_nonneg_right hdiv htpos.le
      simp only [μ, T]
      linarith [show 10 * ((betaTotal L a xStar : ℝ) / ((L.layer f1).card : ℝ) * (t : ℝ)) =
          10 * (betaTotal L a xStar : ℝ) / ((L.layer f1).card : ℝ) * (t : ℝ) by ring,
        show 0.7 * δ₀ * ((L.layer f).card : ℝ) / ((L.layer f1).card : ℝ) * (t : ℝ) =
          0.7 * δ₀ * (((L.layer f).card : ℝ) / ((L.layer f1).card : ℝ)) * (t : ℝ) by ring]
    have hCh := card_filter_votingSample_le_of_score_bound L score hscore hμ0 hmean h10 hT1'
    have hSub : (Finset.univ.filter fun ω : VotingSample L t =>
        0.7 * δ₀ * ((L.layer f).card : ℝ) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r)) ⊆
        Finset.univ.filter fun ω : VotingSample L t =>
          T ≤ ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2) := by
      intro ω hω
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hge := (Finset.mem_filter.1 hω).2
      have hSumEq : ∑ jp : Fin ℓ × Fin t, score jp (ω jp.1 jp.2) =
          ((t : ℝ) / ((L.layer f1).card : ℝ)) *
            ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hEach : ∀ j : Fin ℓ,
            ∑ p : Fin t, score (j, p) (ω j p) =
              if f < j then
                ((t : ℝ) / ((L.layer f1).card : ℝ)) * gammaSet L t ω j (W j)
              else 0 := by
          intro j
          split_ifs with hlt
          · have h1 : ∑ p : Fin t, score (j, p) (ω j p) =
                ((Finset.univ.filter fun p : Fin t => (ω j p).1 ∈ W j).card : ℝ) *
                  (((L.layer j).card : ℝ) / ((L.layer f1).card : ℝ)) := by
              simp [score, hlt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            rw [h1]; simp only [gammaSet]; field_simp
          · exact Finset.sum_eq_zero fun p _ => by simp [score, hlt]
        simp_rw [hEach, ← Finset.sum_filter]
      rw [hSumEq]
      have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg htpos.le hNf1Pos.le)
      have hTrew : (t : ℝ) / ((L.layer f1).card : ℝ) * (0.7 * δ₀ * ((L.layer f).card : ℝ)) = T := by
        simp only [T]; ring
      linarith
    have hCoeff : 3 * μ / T ≤ 5 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ)) := by
      have heq : 3 * μ / T =
          (3 / 0.7) * ((betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) := by
        simp only [μ, T]; field_simp
      rw [heq]
      have h307 : (3 : ℝ) / 0.7 ≤ 5 := by norm_num
      have hnn : 0 ≤ (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ)) := by positivity
      calc (3 / 0.7) * ((betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ)))
          ≤ 5 * ((betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer f).card : ℝ))) :=
            mul_le_mul_of_nonneg_right h307 hnn
        _ = _ := by ring
    have hExpLe : Real.exp (-(T - 1)) ≤ Real.exp (-(0.1 * δ₀ * (t : ℝ) - 1)) :=
      Real.exp_le_exp.2 (by linarith)
    refine (Nat.cast_le.2 (Finset.card_le_card hSub)).trans (hCh.trans ?_)
    have hProd := mul_le_mul hCoeff hExpLe (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right hProd (Nat.cast_nonneg _)
  · -- When `f` is the last layer, `{r | f < r}` is empty, so the sum is `0 < 0.7 δ₀ n_f`.
    have hemp : (Finset.univ.filter fun ω : VotingSample L t =>
        0.7 * δ₀ * ((L.layer f).card : ℝ) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => f < r), gammaSet L t ω r (W r)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      have hgtEmpty : Finset.univ.filter (fun r : Fin ℓ => f < r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hr
        have : f.val < r.val := hr
        omega
      rw [hgtEmpty, Finset.sum_empty]
      push Not
      positivity
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### First Claim of Lemma `lem:min` (`main.tex:1085, 1325–1370`) -/

/-- **First Claim of Lemma `lem:min` (`main.tex:1085, 1325–1370`)**: conditioned on `AllTauGood`
(occurring with probability at least `1/2`), any empirical minimizer `choose ω` differs from `xStar`
with conditional probability at most `200 * OPT / (δ₀ * n_{ℓ-1})`. -/
theorem voting_mistake_prob_le {n k ℓ t : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ ε : ℝ} (L : LayerSystem u δ₀ ℓ) (hℓ : 0 < ℓ)
    (a : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin k))
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hτ : τ < δ₀ / 100) (hε : 0 < ε)
    (hxStar : xStar ∈ L.subspace ⟨ℓ - 1, by omega⟩)
    (choose : VotingSample L t → EuclideanSpace ℝ (Fin k))
    (hchoose : ∀ ω, IsVotingMinimizer L hℓ a t ω (choose ω))
    [hDecG : DecidablePred (AllTauGood L τ t)]
    [hDecNe : DecidablePred fun ω : VotingSample L t => choose ω ≠ xStar]
    (hGoodProb : (Fintype.card (VotingSample L t) : ℝ) / 2 ≤
      ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ))
    (ht : votingSampleSize k ℓ δ₀ ε ≤ t) :
    let Good := Finset.univ.filter (AllTauGood L τ t)
    ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
      (200 * (betaTotal L a xStar : ℝ) /
        (δ₀ * ((L.layer ⟨ℓ - 1, by omega⟩).card : ℝ))) * (Good.card : ℝ) := by
  classical
  obtain rfl : hDecG = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hDecNe = fun _ => @instDecidableNot _ (Classical.propDecidable _) :=
    Subsingleton.elim _ _
  intro Good
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hNlastPos : (0 : ℝ) < ((L.layer last).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty last))
  by_cases hBig : 0.01 * δ₀ * ((L.layer last).card : ℝ) ≤ (betaTotal L a xStar : ℝ)
  · -- Trivial bound `|Good.filter _| ≤ |Good| ≤ (200 OPT / (δ₀ n_{ℓ-1})) |Good|`.
    have hge1 : 1 ≤ 200 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ)) := by
      rw [one_le_div (mul_pos hδ₀ hNlastPos)]; linarith
    have hRes : ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
        (200 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) * (Good.card : ℝ) := by
      calc ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ)
          ≤ (Good.card : ℝ) := Nat.cast_le.2 (Finset.card_filter_le _ _)
        _ = 1 * (Good.card : ℝ) := (one_mul _).symm
        _ ≤ (200 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
              (Good.card : ℝ) :=
            mul_le_mul_of_nonneg_right hge1 (Nat.cast_nonneg _)
    convert hRes using 2
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  · push Not at hBig
    set ε₀ : ℝ := min ε 1
    have hε₀pos : 0 < ε₀ := lt_min hε zero_lt_one
    have hε₀le : ε₀ ≤ 1 := min_le_right ε 1
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hℓ
    have htCh : 10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀ ≤ (t : ℝ) := by
      have h1 : Nat.ceil (10 * (1 + Real.log (4800 * (ℓ : ℝ) / (ε₀ * δ₀))) / δ₀) + 1 ≤ t :=
        (le_max_left _ _).trans ht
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
    -- By `voting_eq_target_of_gamma_le`, `ω ∈ Good ∧ choose ω ≠ xStar` implies
    -- `∃ i, γ_i(W_i) > 0.1 δ₀ n_i`.
    let W (j : Fin ℓ) : Finset (Fin n) := (L.layer j).filter fun q => ⟪xStar, u q⟫_ℝ ≠ a q
    have hSub : Good.filter (fun ω => choose ω ≠ xStar) ⊆
        (Finset.univ : Finset (Fin ℓ)).biUnion fun i =>
          Finset.univ.filter fun ω : VotingSample L t =>
            0.1 * δ₀ * ((L.layer i).card : ℝ) < gammaSet L t ω i (W i) := by
      intro ω hω
      obtain ⟨hωG, hne⟩ := Finset.mem_filter.1 hω
      have hgood : AllTauGood L τ t ω := (Finset.mem_filter.1 hωG).2
      by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists,
        not_lt] at hnot
      exact hne (voting_eq_target_of_gamma_le L hℓ a xStar (choose ω) htpos hδ₀ hτ hxStar
        hgood (hchoose ω) hnot)
    have hEach : ∀ i : Fin ℓ,
        ((Finset.univ.filter fun ω : VotingSample L t =>
          0.1 * δ₀ * ((L.layer i).card : ℝ) < gammaSet L t ω i (W i)).card : ℝ) ≤
        (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
          (ε₀ * δ₀ / (4800 * (ℓ : ℝ))) * (Fintype.card (VotingSample L t) : ℝ) := by
      intro i
      have hNiGe : ((L.layer last).card : ℝ) ≤ ((L.layer i).card : ℝ) :=
        layer_card_anti L (show i ≤ last by change i.val ≤ ℓ - 1; omega)
      have hSmall : (betaTotal L a xStar : ℝ) < 0.01 * δ₀ * ((L.layer i).card : ℝ) :=
        lt_of_lt_of_le hBig (mul_le_mul_of_nonneg_left hNiGe (by positivity))
      have h1 := prob_single_layer_gamma_gt_le L a xStar hδ₀ hT1 i hSmall
      have hFrac : 30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer i).card : ℝ)) ≤
          30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hδ₀ hNlastPos)
          (mul_le_mul_of_nonneg_left hNiGe hδ₀.le)
      refine h1.trans ?_
      have hProd := mul_le_mul hFrac hExpBound (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right hProd (Nat.cast_nonneg _)
    have hUnion : ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
        ∑ i : Fin ℓ, ((Finset.univ.filter fun ω : VotingSample L t =>
          0.1 * δ₀ * ((L.layer i).card : ℝ) < gammaSet L t ω i (W i)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    have hTot : ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
        (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
          (ε₀ * δ₀ / 4800) * (Fintype.card (VotingSample L t) : ℝ) := by
      calc ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ)
          ≤ ∑ _i : Fin ℓ,
              ((30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
                (ε₀ * δ₀ / (4800 * (ℓ : ℝ))) * (Fintype.card (VotingSample L t) : ℝ)) :=
            hUnion.trans (Finset.sum_le_sum fun i _ => hEach i)
        _ = (ℓ : ℝ) * ((30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
              (ε₀ * δ₀ / (4800 * (ℓ : ℝ))) * (Fintype.card (VotingSample L t) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
              (ε₀ * δ₀ / 4800) * (Fintype.card (VotingSample L t) : ℝ) := by
            field_simp
    have hCardLe : (Fintype.card (VotingSample L t) : ℝ) ≤ 2 * (Good.card : ℝ) := by linarith
    have hED1 : ε₀ * δ₀ / 4800 ≤ 1 := by
      have : ε₀ * δ₀ ≤ 1 := by nlinarith
      linarith
    have hRes : ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ) ≤
        (200 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) * (Good.card : ℝ) := by
      calc ((Good.filter fun ω => choose ω ≠ xStar).card : ℝ)
          ≤ (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
              1 * (2 * (Good.card : ℝ)) := by
            refine hTot.trans ?_
            have h1 : (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) *
                (ε₀ * δ₀ / 4800) ≤
                (30 * (betaTotal L a xStar : ℝ) / (δ₀ * ((L.layer last).card : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hED1 (by positivity)
            exact mul_le_mul h1 hCardLe (Nat.cast_nonneg _) (by positivity)
        _ = (60 * (betaTotal L a xStar : ℝ) /
              (δ₀ * ((L.layer last).card : ℝ))) * (Good.card : ℝ) := by
            ring
        _ ≤ (200 * (betaTotal L a xStar : ℝ) /
              (δ₀ * ((L.layer last).card : ℝ))) * (Good.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith [Nat.cast_nonneg (α := ℝ) (betaTotal L a xStar)]
    convert hRes using 2
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

end Papers.arxiv_2311_00892
