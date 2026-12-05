module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v1), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.SubspaceSensing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_04984.PiecewiseLinearExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# ReLU Generative Networks and Hyperplane-Arrangement Counting

Formalizes $(k, d, n)$-generative ReLU neural networks, their range cones and self-difference
cones, average hidden width, and the central hyperplane-arrangement and Sauer--Shelah affine-piece
counting bounds.

## Main declarations

- `Papers.arxiv_2310_04984.GenerativeNetwork`: $(k, d, n)$-generative ReLU network structure.
- `Papers.arxiv_2310_04984.GenerativeNetwork.evalVec` and
  `Papers.arxiv_2310_04984.GenerativeNetwork.eval`: coordinate and Euclidean evaluation maps.
- `Papers.arxiv_2310_04984.GenerativeNetwork.rangeCone` and
  `Papers.arxiv_2310_04984.GenerativeNetwork.diffCone`: range cone and self-difference cone.
- `Papers.arxiv_2310_04984.GenerativeNetwork.avgHiddenWidth`: geometric mean hidden width
  $\bar{k}$.
- `Papers.arxiv_2310_04984.realizedSignPatterns`,
  `Papers.arxiv_2310_04984.card_realizedSignPatterns_le`, and
  `Papers.arxiv_2310_04984.two_mul_sum_choose_le`: central hyperplane arrangement sign-pattern
  counting and Sauer--Shelah binomial bound.

## Source correspondence

- `ms.tex`: Definition `\label{kdn-generative_network}`.
- `supp.tex`: Lemma `\label{lemma:counting-affine-pieces}`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_04984

variable {k d n : ℕ}

/-! ### 1. Generative network structure, evaluation, cones, and average hidden width -/

section GenerativeNetworkDef

/-- A `(k, d, n)`-generative ReLU neural network with layer widths `k = k₀ ≤ k₁, ..., k_{d-1} ≤ n`,
applying ReLU after each of the first `d - 1` linear layers and no activation on the output
layer. -/
@[ext]
structure GenerativeNetwork (k d n : ℕ) where
  /-- Layer widths `k₀, k₁, ..., k_d` from input dimension `k` to output dimension `n`. -/
  dims : Fin (d + 1) → ℕ
  /-- Weight matrices `W^{(i)} ∈ ℝ^{k_i × k_{i-1}}` for `i = 1, ..., d`. -/
  weights : (i : Fin d) → Matrix (Fin (dims i.succ)) (Fin (dims i.castSucc)) ℝ
  two_le_k : 2 ≤ k
  dims_zero : dims 0 = k
  dims_last : dims (Fin.last d) = n
  k_le_dims : ∀ i : Fin (d + 1), k ≤ dims i
  dims_le_n : ∀ i : Fin (d + 1), dims i ≤ n

/-- Latent dimension `k` is at least `1`. -/
theorem GenerativeNetwork.one_le_k (G : GenerativeNetwork k d n) : 1 ≤ k :=
  le_trans (by decide) G.two_le_k

/-- Latent dimension `k` is strictly positive. -/
theorem GenerativeNetwork.k_pos (G : GenerativeNetwork k d n) : 0 < k :=
  lt_of_lt_of_le (by decide) G.two_le_k

/-- Latent dimension `k` is at most ambient dimension `n`. -/
theorem GenerativeNetwork.k_le_n (G : GenerativeNetwork k d n) : k ≤ n :=
  G.dims_last ▸ G.k_le_dims (Fin.last d)

/-- Ambient dimension `n` is at least `1`. -/
theorem GenerativeNetwork.one_le_n (G : GenerativeNetwork k d n) : 1 ≤ n :=
  le_trans G.one_le_k G.k_le_n

/-- Ambient dimension `n` is strictly positive. -/
theorem GenerativeNetwork.n_pos (G : GenerativeNetwork k d n) : 0 < n :=
  lt_of_lt_of_le G.k_pos G.k_le_n

/-- Every layer dimension is at least `1`. -/
theorem GenerativeNetwork.one_le_dims (G : GenerativeNetwork k d n) (i : Fin (d + 1)) :
    1 ≤ G.dims i :=
  le_trans G.one_le_k (G.k_le_dims i)

/-- Coordinate-space evaluation of a `(k, d, n)`-generative network `G`: applies `d - 1` hidden
ReLU layers followed by the final linear layer without activation. -/
def GenerativeNetwork.evalVec (G : GenerativeNetwork k d n) (z : Fin k → ℝ) : Fin n → ℝ :=
  match d, G with
  | 0, G => fun i ↦ z (Fin.cast (G.dims_last.symm.trans G.dims_zero) i)
  | L + 1, G =>
      let dimsH : Fin (L + 1) → ℕ := fun j ↦ G.dims j.castSucc
      let weightsH : (l : Fin L) →
          Matrix (Fin (dimsH l.succ)) (Fin (dimsH l.castSucc)) ℝ :=
        fun l ↦ G.weights l.castSucc
      let z₀ : Fin (dimsH 0) → ℝ := fun i ↦ z (Fin.cast G.dims_zero i)
      let h := TauCeti.Probability.reluNet dimsH weightsH z₀
      fun i ↦ (G.weights (Fin.last L)).mulVec h (Fin.cast G.dims_last.symm i)

/-- Evaluation of a `(k, d, n)`-generative network on `EuclideanSpace ℝ (Fin k)`. -/
def GenerativeNetwork.eval (G : GenerativeNetwork k d n)
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (G.evalVec z.ofLp)

/-- Coordinate evaluation of `G.eval z` agrees with `G.evalVec z.ofLp`. -/
@[simp, grind =]
theorem GenerativeNetwork.ofLp_eval (G : GenerativeNetwork k d n)
    (z : EuclideanSpace ℝ (Fin k)) :
    (G.eval z).ofLp = G.evalVec z.ofLp := by rfl

/-- Unfolding `G.evalVec` for depth `d = 0`. -/
theorem GenerativeNetwork.evalVec_zero (G : GenerativeNetwork k 0 n) (z : Fin k → ℝ) :
    G.evalVec z = fun i ↦ z (Fin.cast (G.dims_last.symm.trans G.dims_zero) i) := by rfl

/-- Unfolding `G.evalVec` for positive depth `d = L + 1`. -/
theorem GenerativeNetwork.evalVec_succ {L : ℕ} (G : GenerativeNetwork k (L + 1) n)
    (z : Fin k → ℝ) :
    G.evalVec z =
      fun i ↦ (G.weights (Fin.last L)).mulVec
        (TauCeti.Probability.reluNet (fun j : Fin (L + 1) ↦ G.dims j.castSucc)
          (fun l : Fin L ↦ G.weights l.castSucc) (fun j ↦ z (Fin.cast G.dims_zero j)))
        (Fin.cast G.dims_last.symm i) := by rfl

private lemma relu_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    TauCeti.Probability.relu (c * t) = c * TauCeti.Probability.relu t := by
  simp only [TauCeti.Probability.relu_def]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left (mul_nonneg hc ht), max_eq_left ht]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc ht), max_eq_right ht, mul_zero]

private lemma reluVec_smul_of_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin m → ℝ) :
    TauCeti.Probability.reluVec (c • x) = c • TauCeti.Probability.reluVec x := by
  ext i
  simp only [TauCeti.Probability.reluVec_apply, Pi.smul_apply, smul_eq_mul]
  exact relu_smul_of_nonneg hc (x i)

private lemma reluNet_smul_of_nonneg : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    {c : ℝ}, 0 ≤ c → ∀ (z : Fin (dims 0) → ℝ),
    TauCeti.Probability.reluNet dims W (c • z) = c • TauCeti.Probability.reluNet dims W z
  | 0, dims, W, _, _, z => by
    rw [TauCeti.Probability.reluNet_zero, TauCeti.Probability.reluNet_zero]
  | L + 1, dims, W, c, hc, z => by
    have ih :
        TauCeti.Probability.reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) (c • z) =
        c • TauCeti.Probability.reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) z :=
      reluNet_smul_of_nonneg (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) hc z
    rw [TauCeti.Probability.reluNet_succ, TauCeti.Probability.reluNet_succ, ih,
      Matrix.mulVec_smul, reluVec_smul_of_nonneg hc]

/-- Positive homogeneity of `G.eval`: `G(c z) = c G(z)` for all `c ≥ 0`. -/
theorem GenerativeNetwork.eval_smul_of_nonneg (G : GenerativeNetwork k d n)
    (c : ℝ) (hc : 0 ≤ c) (z : EuclideanSpace ℝ (Fin k)) :
    G.eval (c • z) = c • G.eval z := by
  apply WithLp.ofLp_injective 2
  ext i
  cases d with
  | zero => rfl
  | succ L =>
    have hsmul :
        (fun j : Fin (G.dims (0 : Fin (L + 1)).castSucc) ↦
          (c • z).ofLp (Fin.cast G.dims_zero j)) =
        c • (fun j : Fin (G.dims (0 : Fin (L + 1)).castSucc) ↦
          z.ofLp (Fin.cast G.dims_zero j)) := by
      ext j
      rfl
    change G.evalVec (c • z).ofLp i = c * G.evalVec z.ofLp i
    rw [G.evalVec_succ, G.evalVec_succ, hsmul, reluNet_smul_of_nonneg _ _ hc, Matrix.mulVec_smul]
    rfl

/-- `G.eval 0 = 0`. -/
@[simp]
theorem GenerativeNetwork.eval_zero (G : GenerativeNetwork k d n) :
    G.eval 0 = 0 := by
  simpa using G.eval_smul_of_nonneg 0 le_rfl 0

private lemma continuous_relu : Continuous TauCeti.Probability.relu := by
  rw [show TauCeti.Probability.relu = fun t : ℝ ↦ max t 0 from
    funext TauCeti.Probability.relu_def]
  exact continuous_id.max continuous_const

private lemma continuous_reluVec {m : ℕ} : Continuous (TauCeti.Probability.reluVec (m := m)) := by
  rw [show (TauCeti.Probability.reluVec (m := m)) =
    fun x : Fin m → ℝ ↦ fun i ↦ TauCeti.Probability.relu (x i) from
    funext fun x ↦ funext (TauCeti.Probability.reluVec_apply x)]
  exact continuous_pi fun i ↦ continuous_relu.comp (continuous_apply i)

private lemma continuous_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Continuous (M.mulVec : (Fin b → ℝ) → (Fin a → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin b → ℝ ↦ ∑ j : Fin b, M i j * x j
  induction (Finset.univ : Finset (Fin b)) using Finset.induction with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_apply j)).add ih

private lemma continuous_reluNet : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ),
    Continuous (TauCeti.Probability.reluNet dims W)
  | 0, dims, W => by
    rw [show TauCeti.Probability.reluNet dims W = id from
      funext (TauCeti.Probability.reluNet_zero dims W)]
    exact continuous_id
  | L + 1, dims, W => by
    rw [show TauCeti.Probability.reluNet dims W =
      fun z ↦ TauCeti.Probability.reluVec ((W (Fin.last L)).mulVec
        (TauCeti.Probability.reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) z)) from
      funext (TauCeti.Probability.reluNet_succ dims W)]
    exact continuous_reluVec.comp <| (continuous_mulVec (W (Fin.last L))).comp <|
      continuous_reluNet (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc)

/-- `G.eval` is continuous. -/
theorem GenerativeNetwork.continuous_eval (G : GenerativeNetwork k d n) :
    Continuous G.eval := by
  let eOut : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let eIn : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv
  have hvec : Continuous G.evalVec := by
    cases d with
    | zero =>
      rw [show G.evalVec = fun (z : Fin k → ℝ) (i : Fin n) ↦
          z (Fin.cast (G.dims_last.symm.trans G.dims_zero) i) from funext G.evalVec_zero]
      exact continuous_pi fun i ↦ continuous_apply _
    | succ L =>
      rw [show G.evalVec = fun (z : Fin k → ℝ) (i : Fin n) ↦
          (G.weights (Fin.last L)).mulVec
            (TauCeti.Probability.reluNet (fun j : Fin (L + 1) ↦ G.dims j.castSucc)
              (fun l : Fin L ↦ G.weights l.castSucc) (fun j ↦ z (Fin.cast G.dims_zero j)))
            (Fin.cast G.dims_last.symm i) from funext G.evalVec_succ]
      let φ : (Fin k → ℝ) → Fin (G.dims (Fin.last (L + 1))) → ℝ := fun z ↦
        (G.weights (Fin.last L)).mulVec
          (TauCeti.Probability.reluNet (fun j : Fin (L + 1) ↦ G.dims j.castSucc)
            (fun l : Fin L ↦ G.weights l.castSucc) (fun j ↦ z (Fin.cast G.dims_zero j)))
      have hφ : Continuous φ :=
        (continuous_mulVec (G.weights (Fin.last L))).comp <|
          (continuous_reluNet _ _).comp <| continuous_pi fun j ↦ continuous_apply _
      exact continuous_pi fun i ↦ (continuous_apply (Fin.cast G.dims_last.symm i)).comp hφ
  exact eOut.continuous.comp (hvec.comp eIn.continuous)

/-- The range cone `range(G) ⊆ ℝ^n` of a generative network `G`. -/
def GenerativeNetwork.rangeCone (G : GenerativeNetwork k d n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range G.eval

/-- Definitional unfolding of `G.rangeCone`. -/
theorem GenerativeNetwork.rangeCone_def (G : GenerativeNetwork k d n) :
    G.rangeCone = Set.range G.eval := by rfl

/-- Membership characterization of `G.rangeCone`. -/
@[simp, grind =]
theorem GenerativeNetwork.mem_rangeCone_iff (G : GenerativeNetwork k d n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ G.rangeCone ↔ ∃ z, G.eval z = x := by rfl

/-- `0 ∈ G.rangeCone`. -/
theorem GenerativeNetwork.zero_mem_rangeCone (G : GenerativeNetwork k d n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ G.rangeCone :=
  ⟨0, G.eval_zero⟩

/-- `G.rangeCone` is nonempty. -/
theorem GenerativeNetwork.rangeCone_nonempty (G : GenerativeNetwork k d n) :
    G.rangeCone.Nonempty :=
  ⟨0, G.zero_mem_rangeCone⟩

/-- `G.rangeCone` is closed under nonnegative scalar multiplication. -/
theorem GenerativeNetwork.rangeCone_smul (G : GenerativeNetwork k d n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G.rangeCone) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ G.rangeCone := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨c • z, G.eval_smul_of_nonneg c hc z⟩

/-- The self-difference cone `range(G) - range(G) ⊆ ℝ^n` of a generative network `G`. -/
def GenerativeNetwork.diffCone (G : GenerativeNetwork k d n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  G.rangeCone - G.rangeCone

/-- Definitional unfolding of `G.diffCone`. -/
theorem GenerativeNetwork.diffCone_def (G : GenerativeNetwork k d n) :
    G.diffCone = G.rangeCone - G.rangeCone := by rfl

/-- Membership characterization of `G.diffCone`. -/
@[simp, grind =]
theorem GenerativeNetwork.mem_diffCone_iff (G : GenerativeNetwork k d n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ G.diffCone ↔ ∃ u ∈ G.rangeCone, ∃ v ∈ G.rangeCone, u - v = x :=
  Set.mem_sub

/-- `0 ∈ G.diffCone`. -/
theorem GenerativeNetwork.zero_mem_diffCone (G : GenerativeNetwork k d n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ G.diffCone :=
  ⟨0, G.zero_mem_rangeCone, 0, G.zero_mem_rangeCone, sub_zero 0⟩

/-- `G.diffCone` is nonempty. -/
theorem GenerativeNetwork.diffCone_nonempty (G : GenerativeNetwork k d n) :
    G.diffCone.Nonempty :=
  ⟨0, G.zero_mem_diffCone⟩

/-- `G.diffCone` is closed under nonnegative scalar multiplication. -/
theorem GenerativeNetwork.diffCone_smul (G : GenerativeNetwork k d n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G.diffCone) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ G.diffCone := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  exact ⟨c • u, G.rangeCone_smul hu hc, c • v, G.rangeCone_smul hv hc, (smul_sub c u v).symm⟩

/-- `G.rangeCone ⊆ G.diffCone`. -/
theorem GenerativeNetwork.rangeCone_subset_diffCone (G : GenerativeNetwork k d n) :
    G.rangeCone ⊆ G.diffCone := fun x hx ↦
  ⟨x, hx, 0, G.zero_mem_rangeCone, sub_zero x⟩

/-- Geometric mean hidden width `(∏_{ℓ=1}^{d-1} k_ℓ)^{1/(d-1)}` for `2 ≤ d`, and `k` for
`d ≤ 1`. -/
noncomputable def GenerativeNetwork.avgHiddenWidth (G : GenerativeNetwork k d n) : ℝ :=
  if 2 ≤ d then
    (∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ)) ^
      ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
  else
    (k : ℝ)

/-- Definitional unfolding of `G.avgHiddenWidth`. -/
theorem GenerativeNetwork.avgHiddenWidth_def (G : GenerativeNetwork k d n) :
    G.avgHiddenWidth =
      if 2 ≤ d then
        (∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ)) ^
          ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
      else
        (k : ℝ) := by rfl

/-- For `d ≤ 1`, `G.avgHiddenWidth = k`. -/
theorem GenerativeNetwork.avgHiddenWidth_of_le_one (G : GenerativeNetwork k d n) (hd : d ≤ 1) :
    G.avgHiddenWidth = k := by
  rw [GenerativeNetwork.avgHiddenWidth_def, ite_eq_right_iff]
  intro h
  omega

/-- For `2 ≤ d`, `G.avgHiddenWidth = (∏_{ℓ=1}^{d-1} k_ℓ)^{1/(d-1)}`. -/
theorem GenerativeNetwork.avgHiddenWidth_of_two_le (G : GenerativeNetwork k d n) (hd : 2 ≤ d) :
    G.avgHiddenWidth =
      (∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ)) ^
        ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  rw [GenerativeNetwork.avgHiddenWidth_def, ite_eq_left_iff]
  intro h
  exact absurd hd h

/-- For `d = 2`, `G.avgHiddenWidth = G.dims 1`. -/
@[simp]
theorem GenerativeNetwork.avgHiddenWidth_two (G : GenerativeNetwork k 2 n) :
    G.avgHiddenWidth = G.dims 1 := by
  rw [G.avgHiddenWidth_of_two_le le_rfl]
  simp

private lemma rpow_nat_inv_self {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : m ≠ 0) :
    (x ^ m) ^ ((1 : ℝ) / (m : ℝ)) = x := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hm', Real.rpow_one]

private lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- `k ≤ G.avgHiddenWidth` for every generative network `G`. -/
theorem GenerativeNetwork.k_le_avgHiddenWidth (G : GenerativeNetwork k d n) :
    (k : ℝ) ≤ G.avgHiddenWidth := by
  by_cases hd : 2 ≤ d
  · rw [G.avgHiddenWidth_of_two_le hd]
    have hprod : (k : ℝ) ^ (d - 1) ≤
        ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) := by
      calc (k : ℝ) ^ (d - 1)
        _ = ∏ _l : Fin (d - 1), (k : ℝ) := by simp
        _ ≤ ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) :=
            real_finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg k)
              fun l _ ↦ Nat.cast_le.mpr (G.k_le_dims _)
    have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k) (d - 1)) hprod
      (by positivity : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ))
    rwa [rpow_nat_inv_self (Nat.cast_nonneg k) (by omega)] at hrpow
  · rw [G.avgHiddenWidth_of_le_one (by omega)]

/-- `G.avgHiddenWidth ≤ n` for every generative network `G`. -/
theorem GenerativeNetwork.avgHiddenWidth_le_n (G : GenerativeNetwork k d n) :
    G.avgHiddenWidth ≤ n := by
  by_cases hd : 2 ≤ d
  · rw [G.avgHiddenWidth_of_two_le hd]
    have hprod_nonneg : 0 ≤ ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hprod : ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) ≤ (n : ℝ) ^ (d - 1) := by
      calc ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ)
        _ ≤ ∏ _l : Fin (d - 1), (n : ℝ) :=
            real_finset_prod_le_prod Finset.univ _ _
              (fun l _ ↦ Nat.cast_nonneg (G.dims ⟨l.1 + 1, by omega⟩))
              fun l _ ↦ Nat.cast_le.mpr (G.dims_le_n _)
        _ = (n : ℝ) ^ (d - 1) := by simp
    have hrpow := Real.rpow_le_rpow hprod_nonneg hprod
      (by positivity : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ))
    rwa [rpow_nat_inv_self (Nat.cast_nonneg n) (by omega)] at hrpow
  · rw [G.avgHiddenWidth_of_le_one (by omega)]
    exact Nat.cast_le.mpr G.k_le_n

/-- `0 < G.avgHiddenWidth`. -/
theorem GenerativeNetwork.avgHiddenWidth_pos (G : GenerativeNetwork k d n) :
    0 < G.avgHiddenWidth :=
  lt_of_lt_of_le (Nat.cast_pos.mpr G.k_pos) G.k_le_avgHiddenWidth

/-- For `2 ≤ d`, `G.avgHiddenWidth ^ (d - 1) = ∏_{ℓ=1}^{d-1} k_ℓ`. -/
theorem GenerativeNetwork.avgHiddenWidth_rpow_sub_one (G : GenerativeNetwork k d n)
    (hd : 2 ≤ d) :
    G.avgHiddenWidth ^ (d - 1) =
      ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) := by
  rw [G.avgHiddenWidth_of_two_le hd]
  have hprod_nonneg : 0 ≤ ∏ l : Fin (d - 1), (G.dims ⟨l.1 + 1, by omega⟩ : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, one_div_mul_cancel hd1, Real.rpow_one]

end GenerativeNetworkDef

/-! ### 2. Hyperplane-arrangement sign patterns and Sauer--Shelah binomial bound -/

section HyperplaneCounting

/-- Strict sign patterns `(decide (0 < f i x))_i` realized on `V \ ⋃ i, ker (f i)` by a finite
family of linear functionals `f : Fin m → (V →ₗ[ℝ] ℝ)`. -/
noncomputable def realizedSignPatterns {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (f : Fin m → (V →ₗ[ℝ] ℝ)) : Finset (Fin m → Bool) :=
  (Set.toFinite {s : Fin m → Bool |
    ∃ x : V, (∀ i, f i x ≠ 0) ∧ (fun i ↦ decide (0 < f i x)) = s}).toFinset

/-- Definitional unfolding of `realizedSignPatterns`. -/
theorem realizedSignPatterns_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (f : Fin m → (V →ₗ[ℝ] ℝ)) :
    realizedSignPatterns f = (Set.toFinite {s : Fin m → Bool |
      ∃ x : V, (∀ i, f i x ≠ 0) ∧ (fun i ↦ decide (0 < f i x)) = s}).toFinset := by rfl

/-- Membership characterization of `realizedSignPatterns`. -/
@[simp, grind =]
theorem mem_realizedSignPatterns {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (f : Fin m → (V →ₗ[ℝ] ℝ)) (s : Fin m → Bool) :
    s ∈ realizedSignPatterns f ↔
      ∃ x : V, (∀ i, f i x ≠ 0) ∧ (fun i ↦ decide (0 < f i x)) = s :=
  Set.Finite.mem_toFinset _

private lemma choose_sum_recurrence (m j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), m.choose i + ∑ i ∈ Finset.range j, m.choose i =
      ∑ i ∈ Finset.range (j + 1), (m + 1).choose i := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Finset.sum_range_succ' (fun i ↦ (m + 1).choose i) (j + 1), Nat.choose_zero_right,
      Finset.sum_range_succ' (fun i ↦ m.choose i) (j + 1), Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]
    rw [Finset.sum_add_distrib]
    ring

private lemma card_realizedSignPatterns_le_of_finrank_le_one {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank ℝ V ≤ 1) (f : Fin m → (V →ₗ[ℝ] ℝ)) :
    (realizedSignPatterns f).card ≤ 2 * ∑ j ∈ Finset.range 1, Nat.choose (m - 1) j := by
  classical
  have hrhs : 2 * ∑ j ∈ Finset.range 1, Nat.choose (m - 1) j = 2 := by simp
  rw [hrhs]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp h0
    have hempty : realizedSignPatterns f = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro s hs
      obtain ⟨x, hx, _⟩ := (mem_realizedSignPatterns f s).mp hs
      exact hx ⟨0, hm⟩ (by rw [@Subsingleton.elim V hsub x 0, map_zero])
    rw [hempty]
    simp
  · obtain ⟨v₀, hv₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hspan : ℝ ∙ v₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀]; omega)
    by_cases hv₀_zero : ∃ i₀ : Fin m, f i₀ v₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hv₀_zero
      have hempty : realizedSignPatterns f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro s hs
        obtain ⟨x, hx, _⟩ := (mem_realizedSignPatterns f s).mp hs
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ ℝ ∙ v₀)
        exact hx i₀ (by rw [map_smul, smul_eq_mul, hi₀, mul_zero])
      rw [hempty]
      simp
    · push Not at hv₀_zero
      let sPos : Fin m → Bool := fun i ↦ decide (0 < f i v₀)
      let sNeg : Fin m → Bool := fun i ↦ decide (f i v₀ < 0)
      have hsub : realizedSignPatterns f ⊆ {sPos, sNeg} := by
        intro s hs
        obtain ⟨x, hx, rfl⟩ := (mem_realizedSignPatterns f s).mp hs
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ ℝ ∙ v₀)
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          ext i
          simp only [sNeg, map_smul, smul_eq_mul, decide_eq_decide]
          constructor
          · intro hmul
            by_contra hnot
            linarith [mul_nonpos_of_nonpos_of_nonneg ht.le (le_of_not_gt hnot)]
          · exact mul_pos_of_neg_of_neg ht
        · exact absurd (by simp : f ⟨0, hm⟩ ((0 : ℝ) • v₀) = 0) (hx ⟨0, hm⟩)
        · have hs_eq : (fun i ↦ decide (0 < f i (t • v₀))) = sPos := by
            ext i
            simp only [sPos, map_smul, smul_eq_mul, decide_eq_decide]
            exact mul_pos_iff_of_pos_left ht
          rw [hs_eq]
          exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_realizedSignPatterns_le_aux :
    ∀ (m r : ℕ), 1 ≤ r → 1 ≤ m →
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        Module.finrank ℝ V ≤ r → ∀ (f : Fin m → (V →ₗ[ℝ] ℝ)),
          (realizedSignPatterns f).card ≤
            2 * ∑ j ∈ Finset.range r, Nat.choose (m - 1) j
  | 0, _, _, hm, _, _, _, _, _, _ => by omega
  | 1, r, hr, _, V, _, _, _, _, f => by
    have h1 : (realizedSignPatterns f).card ≤ Fintype.card (Fin 1 → Bool) :=
      Finset.card_le_univ _
    have h2 : Fintype.card (Fin 1 → Bool) = 2 := by simp
    have hsum : 1 ≤ ∑ j ∈ Finset.range r, Nat.choose 0 j := by
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
      simpa using Finset.single_le_sum (f := fun j ↦ Nat.choose 0 j) (fun _ _ ↦ Nat.zero_le _) h0
    simp only [Nat.sub_self]
    omega
  | m + 2, 0, hr, _, _, _, _, _, _, _ => by omega
  | m + 2, 1, _, hm, V, _, _, _, hdim, f =>
    card_realizedSignPatterns_le_of_finrank_le_one hm hdim f
  | m + 2, r + 2, _, _, V, _, _, _, hdim, f => by
    classical
    let g : V →ₗ[ℝ] ℝ := f (Fin.last (m + 1))
    let f' : Fin (m + 1) → (V →ₗ[ℝ] ℝ) := fun i ↦ f i.castSucc
    by_cases hg : g = 0
    · have hempty : realizedSignPatterns f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro s hs
        obtain ⟨x, hx, _⟩ := (mem_realizedSignPatterns f s).mp hs
        exact hx (Fin.last (m + 1)) (LinearMap.congr_fun hg x)
      rw [hempty]
      simp
    · obtain ⟨w, hw⟩ : ∃ w : V, g w ≠ 0 := by
        by_contra h
        push Not at h
        exact hg (LinearMap.ext h)
      have hrange : LinearMap.range g = ⊤ := Submodule.eq_top_iff'.mpr fun y ↦
        ⟨(y / g w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker g
      rw [hrange, finrank_top, Module.finrank_self] at hrk
      have hker_dim : Module.finrank ℝ (LinearMap.ker g) ≤ r + 1 := by omega
      let fK : Fin (m + 1) → (LinearMap.ker g →ₗ[ℝ] ℝ) :=
        fun i ↦ (f' i).domRestrict (LinearMap.ker g)
      let res : (Fin (m + 2) → Bool) → (Fin (m + 1) → Bool) := fun s i ↦ s i.castSucc
      have hsnoc_res : ∀ s : Fin (m + 2) → Bool,
          Fin.snoc (res s) (s (Fin.last (m + 1))) = s := fun s ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [res]
      have hres_mem : ∀ {s : Fin (m + 2) → Bool},
          s ∈ realizedSignPatterns f → res s ∈ realizedSignPatterns f' := fun hs ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_realizedSignPatterns f _).mp hs
        exact (mem_realizedSignPatterns f' _).mpr ⟨x, fun i ↦ hx i.castSucc, rfl⟩
      let B₁ : Finset (Fin (m + 1) → Bool) :=
        (realizedSignPatterns f').filter fun s' ↦ Fin.snoc s' true ∈ realizedSignPatterns f
      let B₀ : Finset (Fin (m + 1) → Bool) :=
        (realizedSignPatterns f').filter fun s' ↦ Fin.snoc s' false ∈ realizedSignPatterns f
      have hcard_split : (realizedSignPatterns f).card ≤ B₁.card + B₀.card := by
        rw [← Fintype.card_coe (s := realizedSignPatterns f),
          ← Fintype.card_coe (s := B₁), ← Fintype.card_coe (s := B₀), ← Fintype.card_sum]
        refine Fintype.card_le_of_injective
          (fun s : realizedSignPatterns f ↦
            if h : s.1 (Fin.last (m + 1)) = true then
              Sum.inl ⟨res s.1, Finset.mem_filter.mpr
                ⟨hres_mem s.2, by
                  have hs' : Fin.snoc (res s.1) true = s.1 := by
                    simpa [h] using hsnoc_res s.1
                  exact hs'.symm ▸ s.2⟩⟩
            else
              Sum.inr ⟨res s.1, Finset.mem_filter.mpr
                ⟨hres_mem s.2, by
                  have hf : s.1 (Fin.last (m + 1)) = false := Bool.eq_false_iff.mpr h
                  have hs' : Fin.snoc (res s.1) false = s.1 := by
                    simpa [hf] using hsnoc_res s.1
                  exact hs'.symm ▸ s.2⟩⟩)
          (fun s₁ s₂ heq ↦ by
            apply Subtype.ext
            by_cases h1 : s₁.1 (Fin.last (m + 1)) = true <;>
              by_cases h2 : s₂.1 (Fin.last (m + 1)) = true
            · simp only [h1, ↓reduceDIte, h2] at heq
              have hr : res s₁.1 = res s₂.1 := congrArg Subtype.val (Sum.inl.inj heq)
              rw [← hsnoc_res s₁.1, ← hsnoc_res s₂.1, h1, h2, hr]
            · simp only [h1, ↓reduceDIte, h2] at heq
              cases heq
            · simp only [h1, ↓reduceDIte, h2] at heq
              cases heq
            · simp only [h1, h2] at heq
              have hr : res s₁.1 = res s₂.1 := congrArg Subtype.val (Sum.inr.inj heq)
              have hf1 : s₁.1 (Fin.last (m + 1)) = false := Bool.eq_false_iff.mpr h1
              have hf2 : s₂.1 (Fin.last (m + 1)) = false := Bool.eq_false_iff.mpr h2
              rw [← hsnoc_res s₁.1, ← hsnoc_res s₂.1, hf1, hf2, hr])
      have hunion_sub : B₁ ∪ B₀ ⊆ realizedSignPatterns f' :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hinter_sub : B₁ ∩ B₀ ⊆ realizedSignPatterns fK := by
        intro s' hs'
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hs'
        obtain ⟨⟨_, hs1⟩, ⟨_, hs0⟩⟩ := hs'
        obtain ⟨x₁, hx₁_ne, hx₁_eq⟩ := (mem_realizedSignPatterns f _).mp hs1
        obtain ⟨x₂, hx₂_ne, hx₂_eq⟩ := (mem_realizedSignPatterns f _).mp hs0
        have hg1 : 0 < g x₁ := by
          have hlast := congrFun hx₁_eq (Fin.last (m + 1))
          simpa [g] using hlast
        have hg2 : g x₂ < 0 := by
          have hlast := congrFun hx₂_eq (Fin.last (m + 1))
          have hne : g x₂ ≠ 0 := hx₂_ne (Fin.last (m + 1))
          have hnot : ¬ (0 < g x₂) := by
            intro hpos
            have h1 : decide (0 < f (Fin.last (m + 1)) x₂) = true := decide_eq_true hpos
            rw [hlast, Fin.snoc_last] at h1
            cases h1
          exact lt_of_le_of_ne (le_of_not_gt hnot) hne
        let t : ℝ := (-g x₂) / (g x₁ - g x₂)
        have hdenom : 0 < g x₁ - g x₂ := by linarith
        have ht_pos : 0 < t := div_pos (by linarith) hdenom
        have h1t_pos : 0 < 1 - t := by
          have h1t : 1 - t = g x₁ / (g x₁ - g x₂) := by
            dsimp only [t]
            field_simp [hdenom.ne']
            ring
          rw [h1t]
          exact div_pos hg1 hdenom
        let x₀ : V := t • x₁ + (1 - t) • x₂
        have hx₀_ker : x₀ ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker]
          dsimp only [x₀, t]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          field_simp [hdenom.ne']
          ring
        have hsign : ∀ i : Fin (m + 1),
            if s' i = true then 0 < fK i ⟨x₀, hx₀_ker⟩ else fK i ⟨x₀, hx₀_ker⟩ < 0 := by
          intro i
          have hi1 : decide (0 < f' i x₁) = s' i := by
            simpa [f'] using congrFun hx₁_eq i.castSucc
          have hi2 : decide (0 < f' i x₂) = s' i := by
            simpa [f'] using congrFun hx₂_eq i.castSucc
          split_ifs with hs'i
          · have hgt1 : 0 < f' i x₁ := by
              rw [hs'i, decide_eq_true_eq] at hi1
              exact hi1
            have hgt2 : 0 < f' i x₂ := by
              rw [hs'i, decide_eq_true_eq] at hi2
              exact hi2
            change 0 < f' i (t • x₁ + (1 - t) • x₂)
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact add_pos (mul_pos ht_pos hgt1) (mul_pos h1t_pos hgt2)
          · have hlt1 : f' i x₁ < 0 := by
              have hnot1 : ¬ (0 < f' i x₁) := by
                intro hpos
                exact hs'i (hi1.symm.trans (decide_eq_true hpos))
              exact lt_of_le_of_ne (le_of_not_gt hnot1) (hx₁_ne i.castSucc)
            have hlt2 : f' i x₂ < 0 := by
              have hnot2 : ¬ (0 < f' i x₂) := by
                intro hpos
                exact hs'i (hi2.symm.trans (decide_eq_true hpos))
              exact lt_of_le_of_ne (le_of_not_gt hnot2) (hx₂_ne i.castSucc)
            change f' i (t • x₁ + (1 - t) • x₂) < 0
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact add_neg (mul_neg_of_pos_of_neg ht_pos hlt1) (mul_neg_of_pos_of_neg h1t_pos hlt2)
        refine (mem_realizedSignPatterns fK s').mpr ⟨⟨x₀, hx₀_ker⟩, fun i ↦ ?_, funext fun i ↦ ?_⟩
        · have hi := hsign i
          split_ifs at hi
          · exact hi.ne'
          · exact hi.ne
        · have hi := hsign i
          split_ifs at hi with hs'i
          · rw [decide_eq_true hi, hs'i]
          · have hf : s' i = false := Bool.eq_false_iff.mpr hs'i
            rw [decide_eq_false (not_lt_of_gt hi), hf]
      have ih1 := card_realizedSignPatterns_le_aux (m + 1) (r + 2)
        (by omega) (by omega) V hdim f'
      have ih2 := card_realizedSignPatterns_le_aux (m + 1) (r + 1)
        (by omega) (by omega) (LinearMap.ker g) hker_dim fK
      simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
      calc (realizedSignPatterns f).card
        _ ≤ B₁.card + B₀.card := hcard_split
        _ = (B₁ ∪ B₀).card + (B₁ ∩ B₀).card := (Finset.card_union_add_card_inter B₁ B₀).symm
        _ ≤ (realizedSignPatterns f').card + (realizedSignPatterns fK).card :=
            Nat.add_le_add (Finset.card_le_card hunion_sub) (Finset.card_le_card hinter_sub)
        _ ≤ 2 * ∑ j ∈ Finset.range (r + 2), m.choose j +
              2 * ∑ j ∈ Finset.range (r + 1), m.choose j := Nat.add_le_add ih1 ih2
        _ = 2 * (∑ j ∈ Finset.range (r + 1 + 1), m.choose j +
              ∑ j ∈ Finset.range (r + 1), m.choose j) := by ring
        _ = 2 * ∑ j ∈ Finset.range (r + 2), (m + 1).choose j := by
            rw [choose_sum_recurrence m (r + 1)]

/-- **Central hyperplane arrangement sign-pattern bound**: for `1 ≤ k`, `1 ≤ m`, and `m` linear
functionals on a real vector space `V` of dimension at most `k`, the number of strict sign patterns
realized on `V \ ⋃ i, ker (f i)` is at most `2 * ∑ j ∈ Finset.range k, Nat.choose (m - 1) j`. -/
theorem card_realizedSignPatterns_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hdim : Module.finrank ℝ V ≤ k) (f : Fin m → (V →ₗ[ℝ] ℝ)) :
    (realizedSignPatterns f).card ≤
      2 * ∑ j ∈ Finset.range k, Nat.choose (m - 1) j :=
  card_realizedSignPatterns_le_aux m k hk hm V hdim f

/-- **Sauer--Shelah binomial bound**: for `1 ≤ k ≤ m`,
`2 * ∑ j ∈ Finset.range k, Nat.choose (m - 1) j ≤ (2 * Real.exp 1 * m / k) ^ k`. -/
theorem two_mul_sum_choose_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (2 : ℝ) * ∑ j ∈ Finset.range k, ((m - 1).choose j : ℝ) ≤
      (2 * Real.exp 1 * m / k) ^ k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set x : ℝ := (k : ℝ) / m
  have hx_pos : 0 < x := div_pos hk_pos hm_pos
  have hx_le : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hkm)
  have hsum_pow : x ^ k * ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) ≤ (1 + x) ^ m := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (k + 1), x ^ k * (m.choose j : ℝ)
      _ ≤ ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hx_pos.le hx_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hkm 1))
            (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le _))
      _ = (1 + x) ^ m := by
          rw [add_comm 1 x, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
  have hexp : (1 + x) ^ m ≤ Real.exp 1 ^ k := by
    calc (1 + x) ^ m
      _ ≤ Real.exp x ^ m := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x) m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * 1) := by
          congr 1
          simp only [x]
          field_simp [hm_pos.ne']
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hchoose_le : ∑ j ∈ Finset.range k, ((m - 1).choose j : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) := by
    have h1 : ∑ j ∈ Finset.range k, ((m - 1).choose j : ℝ) ≤
        ∑ j ∈ Finset.range k, (m.choose j : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose j (Nat.sub_le m 1))
    have h2 : ∑ j ∈ Finset.range k, (m.choose j : ℝ) ≤
        ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    exact h1.trans h2
  have hxk_pos : 0 < x ^ k := pow_pos hx_pos k
  have hsum_le : ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) ≤
      (Real.exp 1 * m / k) ^ k := by
    have hmul : x ^ k * ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) ≤
        x ^ k * (Real.exp 1 * m / k) ^ k := by
      calc x ^ k * ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)
        _ ≤ Real.exp 1 ^ k := hsum_pow.trans hexp
        _ = x ^ k * (Real.exp 1 * m / k) ^ k := by
            simp only [x]
            rw [← mul_pow]
            congr 1
            field_simp [hm_pos.ne', hk_pos.ne']
    exact le_of_mul_le_mul_left hmul hxk_pos
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    exact_mod_cast h2k
  calc (2 : ℝ) * ∑ j ∈ Finset.range k, ((m - 1).choose j : ℝ)
    _ ≤ (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) := by
        refine mul_le_mul htwo_le hchoose_le
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ k * (Real.exp 1 * m / k) ^ k :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * Real.exp 1 * m / k) ^ k := by
        rw [← mul_pow]
        ring

end HyperplaneCounting

end Papers.arxiv_2310_04984
