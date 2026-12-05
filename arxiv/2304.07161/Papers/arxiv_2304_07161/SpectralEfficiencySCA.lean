module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.SpectralEfficiency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Efficiency SCA Minorants, Algorithm 1 Convergence, and Fritz-John Stationarity

Formalizes Section III-B2, Algorithm 1, `\eqref{etahat:convex}`, and Remark 1 of
Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`).
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

/-! ### 1. Coordinate Indices and Minorant/Majorant Convexity -/

section MinorantsAndConvexity
variable {d : CellFreeDimensions}

private lemma ant_pos (d : CellFreeDimensions) : (0 : ℝ) < (d.numAntennas : ℝ) :=
  Nat.cast_pos.mpr d.numAntennas_pos
private abbrev iA (m : Fin d.numAPs) : ιSE d := Sum.inl (Sum.inl m)
private abbrev iB (m : Fin d.numAPs) : ιSE d := Sum.inl (Sum.inr (Sum.inl m))
private abbrev iTh (m : Fin d.numAPs) (k : Fin d.numDLUsers) : ιSE d :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inl (m, k))))
private abbrev iVs (l : Fin d.numULUsers) : ιSE d :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
private abbrev iAl (m : Fin d.numAPs) (l : Fin d.numULUsers) : ιSE d :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, l)))))
private abbrev iQU (l : Fin d.numULUsers) : ιSE d := Sum.inr (Sum.inl l)
private abbrev iQD (k : Fin d.numDLUsers) : ιSE d := Sum.inr (Sum.inr (Sum.inl k))
private abbrev iAux (j : ιUplinkAux d) : ιSE d := Sum.inr (Sum.inr (Sum.inr j))
private abbrev iOm (m : Fin d.numAPs) (l : Fin d.numULUsers) : ιSE d := iAux (Sum.inl (m, l))
private abbrev iOB (m : Fin d.numAPs) (q : Fin d.numULUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inl (m, q)))
private abbrev iOT (m : Fin d.numAPs) (l : Fin d.numULUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inl (m, l))))
private abbrev iOH (m : Fin d.numAPs) (l q : Fin d.numULUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l, q)))))
private abbrev iAT (m : Fin d.numAPs) (l : Fin d.numULUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l))))))
private abbrev iAH (m : Fin d.numAPs) (l : Fin d.numULUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))))
private abbrev iEB (i : Fin d.numAPs) (k : Fin d.numDLUsers) : ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))))))
private abbrev iEH (m i : Fin d.numAPs) (l : Fin d.numULUsers) (k : Fin d.numDLUsers) :
    ιSE d :=
  iAux (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, l, k))))))))

private def cLM (idx : ιSE d) : (ιSE d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : ιSE d ↦ ℝ) idx
private lemma cvxOn_sq (L : (ιSE d → ℝ) →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun v ↦ (L v) ^ 2) :=
  (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).comp_linearMap L
private lemma cvxOn_smulSq (c : ℝ) (hc : 0 ≤ c) (L : (ιSE d → ℝ) →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun v ↦ c * (L v) ^ 2) :=
  ((cvxOn_sq L).smul hc).congr fun _ _ ↦ rfl
private lemma cvxOn_fsum {ι : Type*} (s : Finset ι) {f : ι → (ιSE d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s' ha ih =>
      exact ((hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun v _ ↦ by
        simp [Finset.sum_insert ha]
private lemma cvx_sub0 {f g : (ιSE d → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConcaveOn ℝ Set.univ g) : Convex ℝ {v : ιSE d → ℝ | f v - g v ≤ 0} := by
  simpa only [Set.mem_univ, true_and, Pi.sub_apply] using (hf.sub hg).convex_le 0
private lemma cvx_sqLe (i j : ιSE d) : Convex ℝ {v : ιSE d → ℝ | (v i) ^ 2 ≤ v j} := by
  simpa only [Set.mem_ofPred_eq, sub_nonpos, cLM, LinearMap.proj_apply] using
    cvx_sub0 (cvxOn_sq (cLM i)) ((cLM j).concaveOn convex_univ)
private lemma cvx_qpLe (x0 y0 : ℝ) (i j k : ιSE d) :
    Convex ℝ {v : ιSE d → ℝ | quadProdMajorant x0 y0 (v i) (v j) - v k ≤ 0} :=
  cvx_sub0 ((convexOn_quadProdMajorant x0 y0).comp_linearMap ((cLM i).prod (cLM j)))
    ((cLM k).concaveOn convex_univ)
private lemma cvx_nqpLe (x0 y0 : ℝ) (i j : ιSE d) (g : (ιSE d → ℝ) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {v : ιSE d → ℝ | g v + negQuadProdMajorant x0 y0 (v i) (v j) ≤ 0} := by
  have h1 : ConvexOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ negQuadProdMajorant x0 y0 (v i) (v j)) :=
    (convexOn_negQuadProdMajorant x0 y0).comp_linearMap ((cLM i).prod (cLM j))
  simpa only [Set.mem_univ, true_and, Pi.add_apply] using (hg.add h1).convex_le 0
private lemma cvx_qpSub (x0 y0 z0 : ℝ) (i j k : ιSE d) :
    Convex ℝ {v : ιSE d → ℝ |
      quadProdMajorant x0 y0 (v i) (v j) - 2 * z0 * v k + z0 ^ 2 ≤ 0} := by
  have h := cvx_sub0 (((convexOn_quadProdMajorant x0 y0).comp_linearMap
    ((cLM i).prod (cLM j))).add_const (z0 ^ 2)) (((2 * z0) • cLM k).concaveOn convex_univ)
  convert h using 2; ext v
  simp only [Pi.add_apply, Function.comp_apply, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.smul_apply, smul_eq_mul, cLM, LinearMap.proj_apply]
  constructor <;> intro hv <;> linarith
private lemma cvx_set {E : Type*} [AddCommMonoid E] [Module ℝ E] {P : E → Prop} (S : Set E)
    (hS : Convex ℝ S) (h : ∀ v, P v ↔ v ∈ S) : Convex ℝ {v | P v} := by
  rwa [show {v | P v} = S from Set.ext h]
private lemma cvx_ge (i : ιSE d) (b : ℝ) : Convex ℝ {v : ιSE d → ℝ | b ≤ v i} :=
  convex_halfSpace_ge (cLM i).isLinear b
private lemma cvx_le_c (i : ιSE d) (b : ℝ) : Convex ℝ {v : ιSE d → ℝ | v i ≤ b} :=
  convex_halfSpace_le (cLM i).isLinear b
private lemma cvx_Icc (i : ιSE d) (a b : ℝ) :
    Convex ℝ ({v : ιSE d → ℝ | a ≤ v i} ∩ {v | v i ≤ b}) := (cvx_ge i a).inter (cvx_le_c i b)
private lemma prelog_log2_nn (d : CellFreeDimensions) : 0 ≤ prelogFactor d / Real.log 2 :=
  div_nonneg (prelogFactor_pos d).le (Real.log_pos (by norm_num)).le
private lemma le_mul_of_nqp {x0 y0 x y z : ℝ} (h : z + negQuadProdMajorant x0 y0 x y ≤ 0) :
    z ≤ x * y := by linarith [neg_mul_le_negQuadProdMajorant x0 y0 x y]
private lemma mul_le_of_qp {x0 y0 x y z : ℝ} (h : quadProdMajorant x0 y0 x y - z ≤ 0) :
    x * y ≤ z := by linarith [mul_le_quadProdMajorant x0 y0 x y]
private lemma sq_ge_mul_of_qp {x0 y0 x y z0 z : ℝ}
    (h : quadProdMajorant x0 y0 x y - 2 * z0 * z + z0 ^ 2 ≤ 0) : z ^ 2 ≥ x * y := by
  have hsq : 0 ≤ (z - z0) ^ 2 := sq_nonneg _; linarith [mul_le_quadProdMajorant x0 y0 x y]

private lemma ulDen_nn (c : ChannelStatistics d) {aux : UplinkAuxVariables d}
    (hnn : IsNonnegAux aux) (l : Fin d.numULUsers) : 0 ≤ ulSurrogateDenom c aux l := by
  rw [isNonnegAux_iff] at hnn; rw [ulSurrogateDenom_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg m q))
      (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le) (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
        (mul_nonneg (hnn.2.2.2.2.2.2.2 m i l k) (c.betaAP_nonneg m i)) (gammaUL_nonneg c m l))
        (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn.2.2.2.2.2.1 m l) (gammaUL_nonneg c m l))

private lemma logRatio_le_logb {x₀ y₀ x y : ℝ} (hy₀ : 0 < y₀) (hy : 0 < y) :
    (prelogFactor d / Real.log 2) * logRatioMinorant x₀ y₀ x y ≤
      prelogFactor d * Real.logb 2 (1 + x ^ 2 / y) := by
  rw [Real.logb]
  exact (mul_le_mul_of_nonneg_left (logRatioMinorant_le_log hy₀ hy)
    (prelog_log2_nn d)).trans_eq (by ring)

/-- Global concave minorant bound `dlSEMinorant ≤ dlSE` on relaxed base points. -/
theorem dlSEMinorant_le_dlSE {c : ChannelStatistics d} {x0 x : NAFDVariables d}
    (hx0 : IsFeasibleRelaxedBase c x0) (hx : IsFeasibleRelaxedBase c x)
    (k : Fin d.numDLUsers) : dlSEMinorant d c x0 x k ≤ dlSE d c x k := by
  rw [isFeasibleRelaxedBase_iff] at hx0 hx; rw [dlSEMinorant_def, dlSE_def, dlSINR_def]
  exact logRatio_le_logb (dlInterferencePlusNoise_pos c x0 (fun l ↦ (hx0.2.2.2.2.2.1 l).1) k)
    (dlInterferencePlusNoise_pos c x (fun l ↦ (hx.2.2.2.2.2.1 l).1) k)

/-- Global concave minorant bound `ulSEMinorant ≤ ulSurrogateSE`, positive-denom case. -/
theorem ulSEMinorant_le_ulSurrogateSE_of_pos {c : ChannelStatistics d}
    {aux0 aux : UplinkAuxVariables d} {l : Fin d.numULUsers}
    (h0 : 0 < ulSurrogateDenom c aux0 l) (h : 0 < ulSurrogateDenom c aux l) :
    ulSEMinorant d c aux0 aux l ≤ ulSurrogateSE d c aux l := by
  rw [ulSEMinorant_def, ulSurrogateSE_def]; exact logRatio_le_logb h0 h

/-- Global concave minorant bound `ulSEMinorant ≤ ulSurrogateSE`, including `denom = 0`. -/
theorem ulSEMinorant_le_ulSurrogateSE {c : ChannelStatistics d} {x0 x : NAFDVariables d}
    {aux0 aux : UplinkAuxVariables d} {l : Fin d.numULUsers}
    (hx : IsFeasibleRelaxedBase c x) (hnn : IsNonnegAux aux)
    (h0 : 0 < ulSurrogateDenom c aux0 l)
    (haux : IsUplinkAuxApproxFeasible x0 x aux0 aux ∨ IsUplinkAuxFeasible x aux) :
    ulSEMinorant d c aux0 aux l ≤ ulSurrogateSE d c aux l := by
  rcases eq_or_lt_of_le (ulDen_nn c hnn l) with hden0 | hden_pos
  · have hden0' : ulSurrogateDenom c aux l = 0 := hden0.symm
    rw [isFeasibleRelaxedBase_iff] at hx; have hrel := (isRelaxedMode_iff x).mp hx.1
    rw [isNonnegAux_iff] at hnn
    have hal_hat : ∀ m, aux.alphaHat m l * gammaUL c m l = 0 := fun m ↦ by
      have h1 : 0 ≤ c.ulMaxPower * ∑ m', ∑ q,
          (aux.omegaHat m' l q) ^ 2 * c.betaUL m' q * gammaUL c m' l :=
        mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg _ _)) (gammaUL_nonneg c _ l))
      have h2 : 0 ≤ c.dlMaxPower * (d.numAntennas : ℝ) * ∑ m', ∑ i, ∑ k,
          aux.etaHat m' i l k * c.betaAP m' i * gammaUL c m' l * gammaDL c i k :=
        mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le) (Finset.sum_nonneg fun m' _ ↦
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
            (mul_nonneg (hnn.2.2.2.2.2.2.2 m' i l k) (c.betaAP_nonneg m' i))
            (gammaUL_nonneg c m' l)) (gammaDL_nonneg c i k))
      have h3 : ∑ m', aux.alphaHat m' l * gammaUL c m' l = 0 := by
        rw [ulSurrogateDenom_def] at hden0'
        linarith [Finset.sum_nonneg fun m' (_ : m' ∈ Finset.univ) ↦
          mul_nonneg (hnn.2.2.2.2.2.1 m' l) (gammaUL_nonneg c m' l)]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
        mul_nonneg (hnn.2.2.2.2.2.1 m' l) (gammaUL_nonneg c m' l)).mp h3 m (Finset.mem_univ m)
    have hnum0 : ulSurrogateNum c aux l = 0 := by
      rw [ulSurrogateNum_def, Finset.sum_eq_zero fun m _ ↦ ?_, mul_zero]
      rcases mul_eq_zero.mp (hal_hat m) with hah0 | hg0
      · have hchain : (x.alpha m l) ^ 2 ≤ aux.alphaTilde m l ∧
            x.b m * aux.alphaTilde m l ≤ aux.alphaHat m l ∧
            (aux.omega m l) ^ 2 ≤ x.b m * x.varsigma l ∧
            aux.omegaTilde m l ≤ aux.omega m l * x.alpha m l := by
          rcases haux with ha | hf
          · rw [isUplinkAuxApproxFeasible_iff] at ha
            exact ⟨ha.1 m l, mul_le_of_qp (ha.2.2.2.2.2.2.1 m l),
              le_mul_of_nqp (ha.2.2.1 m l), le_mul_of_nqp (ha.2.2.2.2.1 m l)⟩
          · rw [isUplinkAuxFeasible_iff] at hf
            exact ⟨hf.2.2.2.2.1 m l, hf.2.2.2.2.2.1 m l, hf.1 m l, hf.2.2.1 m l⟩
        have hba : x.b m * (x.alpha m l) ^ 2 = 0 := le_antisymm
          ((mul_le_mul_of_nonneg_left hchain.1 (hrel m).2.1).trans (hchain.2.1.trans_eq hah0))
          (mul_nonneg (hrel m).2.1 (sq_nonneg _))
        have hmt0 : aux.omegaTilde m l = 0 := le_antisymm (by
          rcases mul_eq_zero.mp hba with hb0 | ha2
          · have hom0 := sq_eq_zero_iff.mp
              (le_antisymm (hchain.2.2.1.trans_eq (by rw [hb0, zero_mul])) (sq_nonneg _))
            exact hchain.2.2.2.trans_eq (by rw [hom0, zero_mul])
          · exact hchain.2.2.2.trans_eq (by rw [sq_eq_zero_iff.mp ha2, mul_zero])) (hnn.2.2.1 m l)
        rw [hmt0, zero_mul]
      · rw [hg0, mul_zero]
    rw [ulSEMinorant_def, ulSurrogateSE_def, hden0', hnum0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero,
      Real.logb_one, mul_zero, logRatioMinorant_def, zero_div, sub_zero]
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < 1 + (ulSurrogateNum c aux0 l) ^ 2 / ulSurrogateDenom c aux0 l)
    exact mul_nonpos_of_nonneg_of_nonpos (prelog_log2_nn d) (by linarith)
  · exact ulSEMinorant_le_ulSurrogateSE_of_pos h0 hden_pos

private lemma concaveOn_logRatio_comp (x₀ y₀ : ℝ) (L : (ιSE d → ℝ) →ₗ[ℝ] ℝ)
    (g : (ιSE d → ℝ) → ℝ) (hy₀ : 0 < y₀) (hg : ConvexOn ℝ Set.univ g) :
    ConcaveOn ℝ Set.univ (fun v ↦ logRatioMinorant x₀ y₀ (L v) (g v)) := by
  set c0 := Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀
  set c1 := 2 * (x₀ / y₀); set c2 := x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))
  refine ((((concaveOn_const c0 convex_univ).add ((c1 • L).concaveOn convex_univ)).congr
    fun _ _ ↦ rfl).sub ((((cvxOn_sq L).add hg).smul (by positivity : 0 ≤ c2)).congr
      fun _ _ ↦ rfl)).congr fun v _ ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, LinearMap.smul_apply, smul_eq_mul,
    logRatioMinorant_def, c0, c1, c2]; ring

/-- Global concavity of `v ↦ dlSEMinorant d c x0 (fromSEVec v).x k` on `ιSE d → ℝ`. -/
theorem concaveOn_dlSEMinorant {c : ChannelStatistics d} {x0 : NAFDVariables d}
    (hx0 : IsFeasibleRelaxedBase c x0) (k : Fin d.numDLUsers) :
    ConcaveOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ dlSEMinorant d c x0 (fromSEVec v).x k) := by
  rw [isFeasibleRelaxedBase_iff] at hx0
  have hy0 := dlInterferencePlusNoise_pos c x0 (fun l ↦ (hx0.2.2.2.2.2.1 l).1) k
  let L_sig : (ιSE d → ℝ) →ₗ[ℝ] ℝ := ((d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower) •
    ∑ m : Fin d.numAPs, gammaDL c m k • cLM (iTh m k)
  let L_ul : (ιSE d → ℝ) →ₗ[ℝ] ℝ := c.ulMaxPower • ∑ l, c.betaDU k l • cLM (iVs l)
  have hden : ConvexOn ℝ Set.univ (fun v ↦ dlInterferencePlusNoise c (fromSEVec v).x k) :=
    (((cvxOn_fsum Finset.univ fun k' _ ↦ cvxOn_fsum Finset.univ fun m _ ↦
      cvxOn_smulSq _ (mul_nonneg (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le)
        (c.betaDL_nonneg m k)) (gammaDL_nonneg c m k')) (cLM (iTh m k'))).add
      (L_ul.convexOn convex_univ)).add_const 1).congr fun v _ ↦ by
      simp only [Pi.add_apply, dlInterferencePlusNoise_def, fromSEVec_theta, fromSEVec_varsigma,
        L_ul, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, cLM, LinearMap.proj_apply,
        Finset.mul_sum]
      exact congrArg (· + 1) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  refine ((concaveOn_logRatio_comp (dlSignalStrength c x0 k) (dlInterferencePlusNoise c x0 k)
    L_sig _ hy0 hden).smul (prelog_log2_nn d)).congr fun v _ ↦ ?_
  have hsig : L_sig v = dlSignalStrength c (fromSEVec v).x k := by
    simp only [L_sig, dlSignalStrength_def, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul, cLM, LinearMap.proj_apply, fromSEVec_theta]
    exact congrArg (((d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower) * ·)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp only [smul_eq_mul, dlSEMinorant_def, hsig]

/-- Global concavity of `v ↦ ulSEMinorant d c aux0 (fromSEVec v).aux l` on `ιSE d → ℝ`. -/
theorem concaveOn_ulSEMinorant {c : ChannelStatistics d} {aux0 : UplinkAuxVariables d}
    {l : Fin d.numULUsers} (h0 : 0 < ulSurrogateDenom c aux0 l) :
    ConcaveOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ ulSEMinorant d c aux0 (fromSEVec v).aux l) := by
  let L_num : (ιSE d → ℝ) →ₗ[ℝ] ℝ :=
    Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) • ∑ m, gammaUL c m l • cLM (iOT m l)
  let L_eta : (ιSE d → ℝ) →ₗ[ℝ] ℝ := (c.dlMaxPower * (d.numAntennas : ℝ)) •
    ∑ m, ∑ i, ∑ k, (c.betaAP m i * gammaUL c m l * gammaDL c i k) • cLM (iEH m i l k)
  let L_al : (ιSE d → ℝ) →ₗ[ℝ] ℝ := ∑ m, gammaUL c m l • cLM (iAH m l)
  have hden : ConvexOn ℝ Set.univ (fun v ↦ ulSurrogateDenom c (fromSEVec v).aux l) :=
    (((cvxOn_fsum Finset.univ fun m _ ↦ cvxOn_fsum Finset.univ fun q _ ↦
      cvxOn_smulSq _ (mul_nonneg (mul_nonneg c.ulMaxPower_pos.le (c.betaUL_nonneg m q))
        (gammaUL_nonneg c m l)) (cLM (iOH m l q))).add
      (L_eta.convexOn convex_univ)).add (L_al.convexOn convex_univ)).congr fun v _ ↦ by
      simp only [Pi.add_apply, ulSurrogateDenom_def, fromSEVec_omegaHat, fromSEVec_etaHat,
        fromSEVec_alphaHat, L_eta, L_al, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
        cLM, LinearMap.proj_apply, Finset.mul_sum]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  refine ((concaveOn_logRatio_comp (ulSurrogateNum c aux0 l) (ulSurrogateDenom c aux0 l)
    L_num _ h0 hden).smul (prelog_log2_nn d)).congr fun v _ ↦ ?_
  have hnum : L_num v = ulSurrogateNum c (fromSEVec v).aux l := by
    simp only [L_num, ulSurrogateNum_def, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      cLM, LinearMap.proj_apply, fromSEVec_omegaTilde]
    exact congrArg (Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ·)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp only [smul_eq_mul, ulSEMinorant_def, hnum]

/-- Global majorization `modePenalty x ≤ modePenaltyMajorant x0 x`. -/
theorem modePenalty_le_modePenaltyMajorant (x0 x : NAFDVariables d) :
    modePenalty x ≤ modePenaltyMajorant x0 x := by
  rw [modePenalty_def, modePenaltyMajorant_def]
  exact add_le_add (Finset.sum_le_sum fun m _ ↦ sub_sq_le_subSqMajorant (x0.a m) (x.a m))
    (Finset.sum_le_sum fun m _ ↦ sub_sq_le_subSqMajorant (x0.b m) (x.b m))

/-- Global convexity of `v ↦ modePenaltyMajorant x0 (fromSEVec v).x` on `ιSE d → ℝ`. -/
theorem convexOn_modePenaltyMajorant (x0 : NAFDVariables d) :
    ConvexOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ modePenaltyMajorant x0 (fromSEVec v).x) :=
  ((cvxOn_fsum Finset.univ fun m _ ↦ (convexOn_subSqMajorant (x0.a m)).comp_linearMap
    (cLM (iA m))).add (cvxOn_fsum Finset.univ fun m _ ↦
      (convexOn_subSqMajorant (x0.b m)).comp_linearMap (cLM (iB m)))).congr fun v _ ↦ by
      simp only [Pi.add_apply, modePenaltyMajorant_def, fromSEVec_a, fromSEVec_b,
        Function.comp_apply, cLM, LinearMap.proj_apply]

/-- Global convexity of `v ↦ seApproxLagrangian d lam p0 (fromSEVec v)` when `0 ≤ lam`. -/
theorem convexOn_seApproxLagrangian {lam : ℝ} (hlam : 0 ≤ lam) (p0 : SEPenaltyPoint d) :
    ConvexOn ℝ Set.univ (fun v : ιSE d → ℝ ↦ seApproxLagrangian d lam p0 (fromSEVec v)) := by
  let L_epi : (ιSE d → ℝ) →ₗ[ℝ] ℝ := -(∑ l, cLM (iQU l)) - (∑ k, cLM (iQD k))
  refine ((L_epi.convexOn convex_univ).add ((convexOn_modePenaltyMajorant p0.x).smul hlam)).congr
    fun v _ ↦ ?_
  simp only [Pi.add_apply, seApproxLagrangian_def, fromSEVec_qUL, fromSEVec_qDL, L_epi,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, cLM, LinearMap.proj_apply,
    smul_eq_mul]

end MinorantsAndConvexity

/-! ### 2. Printed `\eqref{etahat:convex}` Index Error vs. Repaired Convexification -/

section EtahatDiscrepancy

/-- Self-consistency of `repairedEtahatConvex` at the anchor point. -/
theorem repairedEtahatConvex_self {d : CellFreeDimensions} (aux0 : UplinkAuxVariables d) :
    repairedEtahatConvex aux0 aux0 ↔
      ∀ m i l k, aux0.alphaHat m l * aux0.etaBar i k ≤ aux0.etaHat m i l k := by
  rw [repairedEtahatConvex_iff]; simp only [quadProdMajorant_self, sub_nonpos]

/-- `repairedEtahatConvex` implies the bilinear constraint `\eqref{etahat}`. -/
theorem repairedEtahatConvex_imp_etahat {d : CellFreeDimensions} {aux0 aux : UplinkAuxVariables d}
    (h : repairedEtahatConvex aux0 aux) :
    ∀ m i l k, aux.alphaHat m l * aux.etaBar i k ≤ aux.etaHat m i l k := by
  rw [repairedEtahatConvex_iff] at h; exact fun m i l k ↦ mul_le_of_qp (h m i l k)

/-- Counterexample showing the printed `\eqref{etahat:convex}` (`\hat{\alpha}_{mk}` typo)
rejects a genuine interior feasible anchor `(x0, aux0)` where `repairedEtahatConvex` holds. -/
theorem exists_printedEtahatConvex_failure :
    ∃ (d : CellFreeDimensions) (hK : d.numDLUsers ≤ d.numULUsers)
      (c : ChannelStatistics d) (x0 : NAFDVariables d) (aux0 : UplinkAuxVariables d),
      IsFeasibleRelaxedBase c x0 ∧ IsNonnegAux aux0 ∧ IsUplinkAuxFeasible x0 aux0 ∧
        repairedEtahatConvex aux0 aux0 ∧ ¬ printedEtahatConvex hK aux0 aux0 := by
  let d : CellFreeDimensions := ⟨1, 1, 2, 1, 4, 3, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let c : ChannelStatistics d := ⟨1, 1, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun _ _ ↦ 0, by norm_num, by norm_num, by norm_num, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩
  let x0 : NAFDVariables d :=
    { a := fun _ ↦ 1 / 2, b := fun _ ↦ 1 / 2, theta := fun _ _ ↦ 1 / 2,
      varsigma := fun _ ↦ 1, alpha := fun _ l ↦ if l.val = 0 then 0 else 1 }
  let aux0 : UplinkAuxVariables d := canonicalUplinkAux x0
  have hg : ∀ m k, gammaDL c m k = 3 / 4 := fun _ _ ↦ by rw [gammaDL_def]; norm_num [c, d]
  have hrelB : IsFeasibleRelaxedBase c x0 := by
    rw [isFeasibleRelaxedBase_iff, isRelaxedMode_iff]
    refine ⟨fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun m k ↦ by rw [hg]; norm_num [x0, d],
      fun m ↦ by rw [Fin.sum_univ_one, hg]; norm_num [x0, d],
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ l ↦ by fin_cases l <;> norm_num [x0]⟩
  have hnn : IsNonnegAux aux0 := by
    rw [isNonnegAux_iff]; simp only [aux0, canonicalUplinkAux_omega, canonicalUplinkAux_omegaBar,
      canonicalUplinkAux_omegaTilde, canonicalUplinkAux_omegaHat, canonicalUplinkAux_alphaTilde,
      canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar, canonicalUplinkAux_etaHat]
    refine ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ Real.sqrt_nonneg _,
      fun _ l ↦ mul_nonneg (Real.sqrt_nonneg _) ?_, fun _ l _ ↦ mul_nonneg (Real.sqrt_nonneg _) ?_,
      fun _ _ ↦ sq_nonneg _, fun _ _ ↦ mul_nonneg (by norm_num [x0]) (sq_nonneg _),
      fun _ _ ↦ sq_nonneg _, fun _ _ _ _ ↦ by dsimp [x0]; positivity⟩ <;>
      (dsimp [x0]; split_ifs <;> norm_num)
  have haux : IsUplinkAuxFeasible x0 aux0 := by
    rw [isUplinkAuxFeasible_iff]; simp only [aux0, canonicalUplinkAux_omega,
      canonicalUplinkAux_omegaBar, canonicalUplinkAux_omegaTilde, canonicalUplinkAux_omegaHat,
      canonicalUplinkAux_alphaTilde, canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar,
      canonicalUplinkAux_etaHat]
    exact ⟨fun _ _ ↦ (Real.sq_sqrt (by norm_num [x0])).le,
      fun _ _ ↦ (Real.sq_sqrt (by norm_num [x0])).ge, fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  have hfail : ¬ printedEtahatConvex (by decide : d.numDLUsers ≤ d.numULUsers) aux0 aux0 := by
    rw [printedEtahatConvex_iff]; intro hpr; have h0 := hpr 0 0 1 0
    simp only [aux0, canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar,
      canonicalUplinkAux_etaHat, Fin.val_zero] at h0; norm_num [x0] at h0
  exact ⟨d, by decide, c, x0, aux0, hrelB, hnn, haux, (repairedEtahatConvex_self aux0).mpr
    ((isUplinkAuxFeasible_iff x0 aux0).mp haux).2.2.2.2.2.2.2, hfail⟩

end EtahatDiscrepancy

/-! ### 3. SCA Feasibility, Convexity, and Algorithm 1 Convergence -/

section SCAAndConvergence
variable {d : CellFreeDimensions}

/-- Strict UL QoS (`0 < sUL l`) guarantees strict positivity of `ulSurrogateDenom` on
`IsFeasibleSERelax`. -/
theorem ulSurrogateDenom_pos_of_isFeasibleSERelax {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p : SEPenaltyPoint d}
    (hsUL : ∀ l, 0 < sUL l) (hp : IsFeasibleSERelax d c sUL sDL p) (l : Fin d.numULUsers) :
    0 < ulSurrogateDenom c p.aux l := by
  rw [isFeasibleSERelax_iff] at hp
  have hse_pos : 0 < ulSurrogateSE d c p.aux l :=
    lt_of_lt_of_le (hsUL l) (le_trans (hp.2.2.2.2.1 l) (hp.2.2.2.1 l))
  rcases eq_or_lt_of_le (ulDen_nn c hp.2.1 l) with h0 | hpos
  · rw [ulSurrogateSE_def, ← h0] at hse_pos; simp at hse_pos
  · exact hpos

private lemma self_uplinkAuxApprox {x : NAFDVariables d} {aux : UplinkAuxVariables d}
    (haux : IsUplinkAuxFeasible x aux) : IsUplinkAuxApproxFeasible x x aux aux := by
  rw [isUplinkAuxFeasible_iff] at haux
  rw [isUplinkAuxApproxFeasible_iff, repairedEtahatConvex_self]
  refine ⟨haux.2.2.2.2.1, haux.2.2.2.2.2.2.1,
    fun m l ↦ by rw [negQuadProdMajorant_self]; linarith [haux.1 m l],
    fun m q ↦ by rw [quadProdMajorant_self]; linarith [haux.2.1 m q],
    fun m l ↦ by rw [negQuadProdMajorant_self]; linarith [haux.2.2.1 m l],
    fun m l q ↦ by rw [quadProdMajorant_self]; linarith [haux.2.2.2.1 m l q],
    fun m l ↦ by rw [quadProdMajorant_self]; linarith [haux.2.2.2.2.2.1 m l],
    haux.2.2.2.2.2.2.2⟩

/-- Any `IsFeasibleSERelax` point with positive `ulSurrogateDenom` belongs to its own convexified
SCA feasible set `IsFeasibleSEApprox`. -/
theorem self_isFeasibleSEApprox {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p0 : SEPenaltyPoint d}
    (hp0 : IsFeasibleSERelax d c sUL sDL p0) (hden : ∀ l, 0 < ulSurrogateDenom c p0.aux l) :
    IsFeasibleSEApprox d c sUL sDL p0 p0 := by
  rw [isFeasibleSERelax_iff] at hp0
  have hrel0 := (isFeasibleRelaxedBase_iff c p0.x).mp hp0.1
  refine (isFeasibleSEApprox_iff d c sUL sDL p0 p0).mpr
    ⟨(isFeasibleSEApproxBase_iff d c p0 p0).mpr ⟨hp0.1, hp0.2.1, self_uplinkAuxApprox hp0.2.2.1,
      fun k ↦ by rw [dlSEMinorant_self d c p0.x (fun l ↦ (hrel0.2.2.2.2.2.1 l).1) k]
                 exact hp0.2.2.2.2.2.1 k,
      fun l ↦ by rw [ulSEMinorant_self d c p0.aux hden l]; exact hp0.2.2.2.1 l⟩,
      hp0.2.2.2.2.1, hp0.2.2.2.2.2.2⟩

/-- Inner approximation soundness: `IsFeasibleSEApprox ⊆ IsFeasibleSERelax`. -/
theorem isFeasibleSEApprox_imp_isFeasibleSERelax {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p0 p : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l)
    (hp : IsFeasibleSEApprox d c sUL sDL p0 p) : IsFeasibleSERelax d c sUL sDL p := by
  rw [isFeasibleSEApprox_iff, isFeasibleSEApproxBase_iff] at hp
  obtain ⟨⟨hx, hnn, hauxA, hdl, hul⟩, hqU, hqD⟩ := hp
  have hA := (isUplinkAuxApproxFeasible_iff p0.x p.x p0.aux p.aux).mp hauxA
  have haux : IsUplinkAuxFeasible p.x p.aux := (isUplinkAuxFeasible_iff p.x p.aux).mpr
    ⟨fun m l ↦ le_mul_of_nqp (hA.2.2.1 m l), fun m q ↦ sq_ge_mul_of_qp (hA.2.2.2.1 m q),
     fun m l ↦ le_mul_of_nqp (hA.2.2.2.2.1 m l), fun m l q ↦ mul_le_of_qp (hA.2.2.2.2.2.1 m l q),
     hA.1, fun m l ↦ mul_le_of_qp (hA.2.2.2.2.2.2.1 m l), hA.2.1,
     repairedEtahatConvex_imp_etahat hA.2.2.2.2.2.2.2⟩
  exact (isFeasibleSERelax_iff d c sUL sDL p).mpr ⟨hx, hnn, haux, fun l ↦ le_trans (hul l)
    (ulSEMinorant_le_ulSurrogateSE hx hnn (hden0 l) (Or.inl hauxA)), hqU,
    fun k ↦ le_trans (hdl k) (dlSEMinorant_le_dlSE hx0 hx k), hqD⟩

private lemma aux_nn_iff (v : ιSE d → ℝ) :
    (∀ j : ιUplinkAux d, 0 ≤ v (iAux j)) ↔ IsNonnegAux (fromSEVec v).aux := by
  rw [isNonnegAux_iff]; simp only [Sum.forall, Prod.forall, fromSEVec_omega, fromSEVec_omegaBar,
    fromSEVec_omegaTilde, fromSEVec_omegaHat, fromSEVec_alphaTilde, fromSEVec_alphaHat,
    fromSEVec_etaBar, fromSEVec_etaHat]

private lemma convex_relaxedBase (c : ChannelStatistics d) :
    Convex ℝ {v : ιSE d → ℝ | IsFeasibleRelaxedBase c (fromSEVec v).x} := by
  have c_mode := convex_iInter fun (m : Fin d.numAPs) ↦
    (cvx_Icc (iA m) 0 1).inter (cvx_Icc (iB m) 0 1)
  have c_sum := convex_iInter fun m : Fin d.numAPs ↦
    (convex_singleton (1 : ℝ)).linear_preimage (cLM (iA m) + cLM (iB m))
  have c_th := convex_iInter₂ fun (m : Fin d.numAPs) (k : Fin d.numDLUsers) ↦ cvx_ge (iTh m k) 0
  have c_aTh := convex_iInter₂ fun m k ↦ cvx_sub0 (cvxOn_smulSq _
    (mul_nonneg (ant_pos d).le (gammaDL_nonneg c m k)) (cLM (iTh m k)))
    ((cLM (iA m)).concaveOn convex_univ)
  have c_pow : Convex ℝ (⋂ m,
      {v : ιSE d → ℝ | ∑ k, gammaDL c m k * (v (iTh m k)) ^ 2 ≤ 1 / (d.numAntennas : ℝ)}) :=
    convex_iInter fun m ↦ by
      simpa only [Set.mem_univ, true_and, cLM, LinearMap.proj_apply] using
        (cvxOn_fsum Finset.univ fun k _ ↦ cvxOn_smulSq _
          (gammaDL_nonneg c m k) (cLM (iTh m k))).convex_le (1 / (d.numAntennas : ℝ))
  have c_vs := convex_iInter fun (l : Fin d.numULUsers) ↦ cvx_Icc (iVs l) 0 1
  have c_al : Convex ℝ (⋂ m, ⋂ l, {v : ιSE d → ℝ | v (iAl m l) ≤ 1} ∩
      {v | -1 ≤ v (iAl m l)}) :=
    convex_iInter₂ fun m l ↦ (cvx_le_c _ 1).inter (cvx_ge _ (-1))
  refine cvx_set _
    ((((((c_mode.inter c_sum).inter c_th).inter c_aTh).inter c_pow).inter c_vs).inter c_al)
    fun v ↦ ?_
  have hab : ∀ t : ℝ, |t| ^ 2 ≤ 1 ↔ t ≤ 1 ∧ -1 ≤ t := fun t ↦ by
    rw [sq_abs]; exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
    LinearMap.add_apply, cLM, LinearMap.proj_apply, Set.mem_ofPred_eq,
    isFeasibleRelaxedBase_iff, isRelaxedMode_iff, fromSEVec_a, fromSEVec_b, fromSEVec_theta,
    fromSEVec_varsigma, fromSEVec_alpha, sub_nonpos, hab, and_assoc]

private lemma convex_uplinkAuxApprox (x0 : NAFDVariables d) (aux0 : UplinkAuxVariables d) :
    Convex ℝ
      {v : ιSE d → ℝ | IsUplinkAuxApproxFeasible x0 (fromSEVec v).x aux0 (fromSEVec v).aux} := by
  have c1 := convex_iInter₂ fun (m : Fin d.numAPs) (l : Fin d.numULUsers) ↦
    cvx_sqLe (iAl m l) (iAT m l)
  have c2 := convex_iInter₂ fun (i : Fin d.numAPs) (k : Fin d.numDLUsers) ↦
    cvx_sqLe (iTh i k) (iEB i k)
  have c3 := convex_iInter₂ fun m l ↦ cvx_nqpLe (x0.b m) (x0.varsigma l) (iB m) (iVs l) _
    (cvxOn_sq (cLM (iOm m l)))
  have c4 := convex_iInter₂ fun (m : Fin d.numAPs) (q : Fin d.numULUsers) ↦
    cvx_qpSub (x0.b m) (x0.varsigma q) (aux0.omegaBar m q) (iB m) (iVs q) (iOB m q)
  have c5 := convex_iInter₂ fun m l ↦ cvx_nqpLe (aux0.omega m l) (x0.alpha m l) (iOm m l)
    (iAl m l) _ ((cLM (iOT m l)).convexOn convex_univ)
  have c6 := convex_iInter₂ fun (m : Fin d.numAPs) (l : Fin d.numULUsers) ↦
    convex_iInter fun (q : Fin d.numULUsers) ↦
      cvx_qpLe (aux0.omegaBar m q) (x0.alpha m l) (iOB m q) (iAl m l) (iOH m l q)
  have c7 := convex_iInter₂ fun (m : Fin d.numAPs) (l : Fin d.numULUsers) ↦
    cvx_qpLe (x0.b m) (aux0.alphaTilde m l) (iB m) (iAT m l) (iAH m l)
  have c8 := convex_iInter₂ fun (m : Fin d.numAPs) (i : Fin d.numAPs) ↦
    convex_iInter₂ fun (l : Fin d.numULUsers) (k : Fin d.numDLUsers) ↦
      cvx_qpLe (aux0.alphaHat m l) (aux0.etaBar i k) (iAH m l) (iEB i k) (iEH m i l k)
  refine cvx_set _
    (((((((c1.inter c2).inter c3).inter c4).inter c5).inter c6).inter c7).inter c8) fun v ↦ ?_
  dsimp only [cLM, LinearMap.proj_apply]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    isUplinkAuxApproxFeasible_iff, repairedEtahatConvex_iff, fromSEVec_alpha, fromSEVec_alphaTilde,
    fromSEVec_theta, fromSEVec_etaBar, fromSEVec_omega, fromSEVec_b, fromSEVec_varsigma,
    fromSEVec_omegaBar, fromSEVec_omegaTilde, fromSEVec_omegaHat, fromSEVec_alphaHat,
    fromSEVec_etaHat, and_assoc]

/-- Convexity of `IsFeasibleSEApproxBase` in `ιSE d → ℝ` (exported for EE/Remark 2). -/
theorem convex_isFeasibleSEApproxBase {c : ChannelStatistics d} {p0 : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l) :
    Convex ℝ {v : ιSE d → ℝ | IsFeasibleSEApproxBase d c p0 (fromSEVec v)} := by
  have c_nn : Convex ℝ {v : ιSE d → ℝ | IsNonnegAux (fromSEVec v).aux} :=
    cvx_set _ (convex_iInter fun j : ιUplinkAux d ↦ cvx_ge (iAux j) 0) fun v ↦ by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, aux_nn_iff]
  have cDL := convex_iInter fun k ↦ by
    simpa only [Set.mem_univ, true_and, Pi.sub_apply] using
      ((concaveOn_dlSEMinorant hx0 k).sub ((cLM (iQD k)).convexOn convex_univ)).convex_ge 0
  have cUL := convex_iInter fun l ↦ by
    simpa only [Set.mem_univ, true_and, Pi.sub_apply] using
      ((concaveOn_ulSEMinorant (hden0 l)).sub ((cLM (iQU l)).convexOn convex_univ)).convex_ge 0
  refine cvx_set _ ((((convex_relaxedBase c).inter c_nn).inter
    (convex_uplinkAuxApprox p0.x p0.aux)).inter (cDL.inter cUL)) fun v ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, cLM, LinearMap.proj_apply,
    sub_nonneg, ge_iff_le, isFeasibleSEApproxBase_iff, fromSEVec_qDL, fromSEVec_qUL, and_assoc]

/-- Convexity of the SCA subproblem feasible set `IsFeasibleSEApprox` in `ιSE d → ℝ`. -/
theorem convex_isFeasibleSEApprox {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p0 : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l) :
    Convex ℝ {v : ιSE d → ℝ | IsFeasibleSEApprox d c sUL sDL p0 (fromSEVec v)} :=
  cvx_set _ (((convex_isFeasibleSEApproxBase hx0 hden0).inter
    (convex_iInter fun l ↦ cvx_ge (iQU l) (sUL l))).inter
    (convex_iInter fun k ↦ cvx_ge (iQD k) (sDL k))) fun v ↦ by
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isFeasibleSEApprox_iff,
        fromSEVec_qUL, fromSEVec_qDL, ge_iff_le, and_assoc]

/-- Algorithm 1 feasibility invariance, monotone objective descent, and convergence of
`sePenaltyLagrangian` along SCA iterates. -/
theorem algorithm1_sca_descent_and_convergence {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {lam : ℝ}
    (hsUL : ∀ l, 0 < sUL l) (hlam : 0 ≤ lam) {p0 : SEPenaltyPoint d}
    (hp0 : IsFeasibleSERelax d c sUL sDL p0) {seq : ℕ → SEPenaltyPoint d} (h0 : seq 0 = p0)
    (hStep : ∀ n, IsFeasibleSEApprox d c sUL sDL (seq n) (seq (n + 1)) ∧
      IsMinOn (seApproxLagrangian d lam (seq n))
        {p | IsFeasibleSEApprox d c sUL sDL (seq n) p} (seq (n + 1))) :
    (∀ n, IsFeasibleSERelax d c sUL sDL (seq n)) ∧
      Antitone (fun n ↦ sePenaltyLagrangian d lam (seq n)) ∧
      Filter.Tendsto (fun n ↦ sePenaltyLagrangian d lam (seq n)) Filter.atTop
        (nhds (sInf (Set.range (fun n ↦ sePenaltyLagrangian d lam (seq n))))) := by
  let F : Set (SEPenaltyPoint d) := {p | IsFeasibleSERelax d c sUL sDL p}
  let FHat : SEPenaltyPoint d → Set (SEPenaltyPoint d) :=
    fun p ↦ {q | IsFeasibleSEApprox d c sUL sDL p q}
  have hSub : ∀ p ∈ F, FHat p ⊆ F := fun p hp _ hq ↦
    isFeasibleSEApprox_imp_isFeasibleSERelax ((isFeasibleSERelax_iff d c sUL sDL p).mp hp).1
      (ulSurrogateDenom_pos_of_isFeasibleSERelax hsUL hp) hq
  have hSelf : ∀ p ∈ F, p ∈ FHat p := fun p hp ↦
    self_isFeasibleSEApprox hp (ulSurrogateDenom_pos_of_isFeasibleSERelax hsUL hp)
  have hMaj : ∀ p ∈ F, ∀ q ∈ FHat p,
      sePenaltyLagrangian d lam q ≤ seApproxLagrangian d lam p q := fun p _ q _ ↦ by
    rw [sePenaltyLagrangian_def, seApproxLagrangian_def]
    linarith [mul_le_mul_of_nonneg_left (modePenalty_le_modePenaltyMajorant p.x q.x) hlam]
  have hEq : ∀ p ∈ F, seApproxLagrangian d lam p p = sePenaltyLagrangian d lam p :=
    fun p _ ↦ by rw [seApproxLagrangian_def, sePenaltyLagrangian_def, modePenaltyMajorant_self]
  have hmem0 : seq 0 ∈ F := by change IsFeasibleSERelax d c sUL sDL (seq 0); rw [h0]; exact hp0
  have hRes := Optimization.sca_iterate_mem_and_antitone hSub hSelf hMaj hEq hmem0 hStep
  exact ⟨hRes.1, hRes.2, Optimization.sca_tendsto_of_bddBelow hSub hSelf hMaj hEq hmem0 hStep
    (bddBelow_sePenaltyLagrangian_isFeasibleSERelax hlam)⟩

end SCAAndConvergence

/-! ### 4. Fritz-John Optimality of Algorithm 1 Fixed Points and Remark 1 -/

section FritzJohnAndRemark1
variable {d : CellFreeDimensions}

/-- Primary linear inequality constraint indices (`a/b`, `\theta`, `\varsigma`, QoS, `\alpha`). -/
abbrev ιSELinPrimary (d : CellFreeDimensions) : Type :=
  (Fin d.numAPs ⊕ Fin d.numAPs ⊕ Fin d.numAPs ⊕ Fin d.numAPs) ⊕
  (Fin d.numAPs × Fin d.numDLUsers) ⊕ (Fin d.numULUsers ⊕ Fin d.numULUsers) ⊕
  (Fin d.numULUsers ⊕ Fin d.numDLUsers) ⊕
  ((Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numULUsers))

/-- Index type for all linear inequality constraints in `\eqref{P:SE:equi:relax:approx}`. -/
abbrev ιSELinIneq (d : CellFreeDimensions) : Type := ιSELinPrimary d ⊕ ιUplinkAux d

/-- Quadratic/power inequality constraints shared verbatim by `sePenaltyNLP` and `seApproxNLP`. -/
abbrev ιSEQuadFixed (d : CellFreeDimensions) : Type :=
  Fin d.numAPs ⊕ (Fin d.numAPs × Fin d.numDLUsers) ⊕
  (Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numDLUsers)

/-- Approximated SE and uplink-auxiliary inequality constraints in `seApproxNLP`. -/
abbrev ιSEQuadApprox (d : CellFreeDimensions) : Type :=
  Fin d.numULUsers ⊕ Fin d.numDLUsers ⊕ (Fin d.numAPs × Fin d.numULUsers) ⊕
  (Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numULUsers) ⊕
  (Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numULUsers × Fin d.numULUsers) ⊕
  (Fin d.numAPs × Fin d.numAPs × Fin d.numULUsers × Fin d.numDLUsers)

/-- Index type for all convex quadratic/nonlinear inequality constraints in
`\eqref{P:SE:equi:relax:approx}`. -/
abbrev ιSEQuadIneq (d : CellFreeDimensions) : Type := ιSEQuadFixed d ⊕ ιSEQuadApprox d

/-- Combined inequality constraint index type for `sePenaltyNLP` and `seApproxNLP`. -/
abbrev ιSEIneq (d : CellFreeDimensions) : Type := ιSELinIneq d ⊕ ιSEQuadIneq d

private def seLinIneqCon (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) :
    ιSELinIneq d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (fun m v ↦ v (iA m)) (Sum.elim (fun m v ↦ 1 - v (iA m))
    (Sum.elim (fun m v ↦ v (iB m)) (fun m v ↦ 1 - v (iB m))))) <|
    Sum.elim (fun p v ↦ v (iTh p.1 p.2)) <|
    Sum.elim (Sum.elim (fun l v ↦ v (iVs l)) (fun l v ↦ 1 - v (iVs l))) <|
    Sum.elim (Sum.elim (fun l v ↦ v (iQU l) - sUL l) (fun k v ↦ v (iQD k) - sDL k)) <|
    Sum.elim (fun p v ↦ 1 - v (iAl p.1 p.2)) (fun p v ↦ v (iAl p.1 p.2) + 1))
    (fun i v ↦ v (iAux i))

private def seQuadFixedCon (c : ChannelStatistics d) : ιSEQuadFixed d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun m v ↦ 1 / (d.numAntennas : ℝ) - ∑ k, gammaDL c m k * (v (iTh m k)) ^ 2) <|
  Sum.elim (fun p v ↦ v (iA p.1) - (d.numAntennas : ℝ) * gammaDL c p.1 p.2 *
    (v (iTh p.1 p.2)) ^ 2) <|
  Sum.elim (fun p v ↦ v (iAT p.1 p.2) - (v (iAl p.1 p.2)) ^ 2)
    (fun p v ↦ v (iEB p.1 p.2) - (v (iTh p.1 p.2)) ^ 2)

private def seQuadPenaltyCon (c : ChannelStatistics d) : ιSEQuadApprox d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun l v ↦ ulSurrogateSE d c (fromSEVec v).aux l - v (iQU l)) <|
  Sum.elim (fun k v ↦ dlSE d c (fromSEVec v).x k - v (iQD k)) <|
  Sum.elim (fun p v ↦ v (iB p.1) * v (iVs p.2) - (v (iOm p.1 p.2)) ^ 2) <|
  Sum.elim (fun p v ↦ (v (iOB p.1 p.2)) ^ 2 - v (iB p.1) * v (iVs p.2)) <|
  Sum.elim (fun p v ↦ v (iOm p.1 p.2) * v (iAl p.1 p.2) - v (iOT p.1 p.2)) <|
  Sum.elim (fun p v ↦ v (iAH p.1 p.2) - v (iB p.1) * v (iAT p.1 p.2)) <|
  Sum.elim (fun p v ↦ v (iOH p.1 p.2.1 p.2.2) - v (iOB p.1 p.2.2) * v (iAl p.1 p.2.1))
    (fun p v ↦ v (iEH p.1 p.2.1 p.2.2.1 p.2.2.2) - v (iAH p.1 p.2.2.1) * v (iEB p.2.1 p.2.2.2))

private def seQuadApproxCon (c : ChannelStatistics d) (p0 : SEPenaltyPoint d) :
    ιSEQuadApprox d → (ιSE d → ℝ) → ℝ :=
  Sum.elim (fun l v ↦ ulSEMinorant d c p0.aux (fromSEVec v).aux l - v (iQU l)) <|
  Sum.elim (fun k v ↦ dlSEMinorant d c p0.x (fromSEVec v).x k - v (iQD k)) <|
  Sum.elim (fun p v ↦ -((v (iOm p.1 p.2)) ^ 2 +
    negQuadProdMajorant (p0.x.b p.1) (p0.x.varsigma p.2) (v (iB p.1)) (v (iVs p.2)))) <|
  Sum.elim (fun p v ↦ -(quadProdMajorant (p0.x.b p.1) (p0.x.varsigma p.2)
    (v (iB p.1)) (v (iVs p.2)) - 2 * p0.aux.omegaBar p.1 p.2 * v (iOB p.1 p.2) +
    (p0.aux.omegaBar p.1 p.2) ^ 2)) <|
  Sum.elim (fun p v ↦ -(v (iOT p.1 p.2) +
    negQuadProdMajorant (p0.aux.omega p.1 p.2) (p0.x.alpha p.1 p.2)
      (v (iOm p.1 p.2)) (v (iAl p.1 p.2)))) <|
  Sum.elim (fun p v ↦ v (iAH p.1 p.2) -
    quadProdMajorant (p0.x.b p.1) (p0.aux.alphaTilde p.1 p.2) (v (iB p.1)) (v (iAT p.1 p.2))) <|
  Sum.elim (fun p v ↦ v (iOH p.1 p.2.1 p.2.2) -
    quadProdMajorant (p0.aux.omegaBar p.1 p.2.2) (p0.x.alpha p.1 p.2.1)
      (v (iOB p.1 p.2.2)) (v (iAl p.1 p.2.1)))
    (fun p v ↦ v (iEH p.1 p.2.1 p.2.2.1 p.2.2.2) -
      quadProdMajorant (p0.aux.alphaHat p.1 p.2.2.1) (p0.aux.etaBar p.2.1 p.2.2.2)
        (v (iAH p.1 p.2.2.1)) (v (iEB p.2.1 p.2.2.2)))

/-- Nonlinear program representation of `\eqref{P:SE:equi:relax}` on `ιSE d → ℝ`. -/
def sePenaltyNLP (d : CellFreeDimensions) (c : ChannelStatistics d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ) :
    NonlinearProgram (ιSE d → ℝ) (Fin d.numAPs) (ιSEIneq d) where
  obj v := sePenaltyLagrangian d lam (fromSEVec v)
  eqCon m v := (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1
  ineqCon := Sum.elim (seLinIneqCon sUL sDL) (Sum.elim (seQuadFixedCon c) (seQuadPenaltyCon c))

/-- Nonlinear program representation of the convexified SCA problem
`\eqref{P:SE:equi:relax:approx}` expanded at `p0` on `ιSE d → ℝ`. -/
def seApproxNLP (d : CellFreeDimensions) (c : ChannelStatistics d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (lam : ℝ) (p0 : SEPenaltyPoint d) :
    NonlinearProgram (ιSE d → ℝ) (Fin d.numAPs) (ιSEIneq d) where
  obj v := seApproxLagrangian d lam p0 (fromSEVec v)
  eqCon m v := (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1
  ineqCon := Sum.elim (seLinIneqCon sUL sDL) (Sum.elim (seQuadFixedCon c) (seQuadApproxCon c p0))

private lemma sq_abs_le_one_iff {t : ℝ} : |t| ^ 2 ≤ 1 ↔ 0 ≤ 1 - t ∧ 0 ≤ t + 1 := by
  rw [sq_abs]; exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma seNLP_feas_iff (c : ChannelStatistics d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (qCon : ιSEQuadApprox d → (ιSE d → ℝ) → ℝ) (v : ιSE d → ℝ) :
    ((∀ m, (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1 = 0) ∧
      ∀ j : ιSEIneq d, 0 ≤ Sum.elim (seLinIneqCon sUL sDL)
        (Sum.elim (seQuadFixedCon c) qCon) j v) ↔
      IsFeasibleRelaxedBase c (fromSEVec v).x ∧ IsNonnegAux (fromSEVec v).aux ∧
        (∀ l, (fromSEVec v).qUL l ≥ sUL l) ∧ (∀ k, (fromSEVec v).qDL k ≥ sDL k) ∧
        (∀ m l, ((fromSEVec v).x.alpha m l) ^ 2 ≤ (fromSEVec v).aux.alphaTilde m l) ∧
        (∀ i k, ((fromSEVec v).x.theta i k) ^ 2 ≤ (fromSEVec v).aux.etaBar i k) ∧
        (∀ j, 0 ≤ qCon j v) := by
  have hnn_iff := aux_nn_iff v; simp only [Sum.forall, Prod.forall] at hnn_iff
  rw [isFeasibleRelaxedBase_iff, isRelaxedMode_iff]
  simp only [seLinIneqCon, seQuadFixedCon, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall,
    sub_eq_zero, sub_nonneg, sq_abs_le_one_iff, fromSEVec_a, fromSEVec_b, fromSEVec_theta,
    fromSEVec_varsigma, fromSEVec_qUL, fromSEVec_qDL, fromSEVec_alpha, fromSEVec_alphaTilde,
    fromSEVec_etaBar, forall_and]; tauto

/-- Exact feasible-set match between `sePenaltyNLP` and `IsFeasibleSERelax`. -/
theorem mem_feasibleSet_sePenaltyNLP_iff (c : ChannelStatistics d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ) (v : ιSE d → ℝ) :
    v ∈ (sePenaltyNLP d c sUL sDL lam).feasibleSet ↔
      IsFeasibleSERelax d c sUL sDL (fromSEVec v) := by
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  change ((∀ m, (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1 = 0) ∧
    ∀ j : ιSEIneq d, 0 ≤ Sum.elim (seLinIneqCon sUL sDL)
      (Sum.elim (seQuadFixedCon c) (seQuadPenaltyCon c)) j v) ↔ _
  rw [seNLP_feas_iff, isFeasibleSERelax_iff, isUplinkAuxFeasible_iff]
  simp only [seQuadPenaltyCon, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, sub_nonneg,
    fromSEVec_qUL, fromSEVec_qDL, fromSEVec_b, fromSEVec_varsigma, fromSEVec_omega,
    fromSEVec_omegaBar, fromSEVec_alpha, fromSEVec_omegaTilde, fromSEVec_alphaHat,
    fromSEVec_alphaTilde, fromSEVec_omegaHat, fromSEVec_etaHat, fromSEVec_etaBar]; tauto

/-- Exact feasible-set match between `seApproxNLP` and `IsFeasibleSEApprox`. -/
theorem mem_feasibleSet_seApproxNLP_iff (c : ChannelStatistics d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (lam : ℝ)
    (p0 : SEPenaltyPoint d) (v : ιSE d → ℝ) :
    v ∈ (seApproxNLP d c sUL sDL lam p0).feasibleSet ↔
      IsFeasibleSEApprox d c sUL sDL p0 (fromSEVec v) := by
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  change ((∀ m, (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1 = 0) ∧
    ∀ j : ιSEIneq d, 0 ≤ Sum.elim (seLinIneqCon sUL sDL)
      (Sum.elim (seQuadFixedCon c) (seQuadApproxCon c p0)) j v) ↔ _
  rw [seNLP_feas_iff, isFeasibleSEApprox_iff, isFeasibleSEApproxBase_iff,
    isUplinkAuxApproxFeasible_iff, repairedEtahatConvex_iff]
  simp only [seQuadApproxCon, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall,
    neg_nonneg, sub_nonneg, sub_nonpos, fromSEVec_qUL, fromSEVec_qDL, fromSEVec_omega,
    fromSEVec_b, fromSEVec_varsigma, fromSEVec_omegaBar, fromSEVec_omegaTilde, fromSEVec_alpha,
    fromSEVec_alphaHat, fromSEVec_alphaTilde, fromSEVec_omegaHat, fromSEVec_etaHat,
    fromSEVec_etaBar]; tauto

private lemma cdC (idx : ιSE d) : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ v idx) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιSE d ↦ ℝ) idx).contDiff
private lemma cdLR (x₀ y₀ : ℝ) {f g : (ιSE d → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun v ↦ logRatioMinorant x₀ y₀ (f v) (g v)) := by
  rw [show (fun v ↦ logRatioMinorant x₀ y₀ (f v) (g v)) = fun v ↦
      (Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀) + (2 * (x₀ / y₀)) * f v -
      (x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))) * ((f v) ^ 2 + g v) by
    ext v; rw [logRatioMinorant_def]; ring]
  exact (contDiff_const.add (contDiff_const.mul hf)).sub (contDiff_const.mul ((hf.pow 2).add hg))
private lemma cdQP (x0 y0 : ℝ) (i j : ιSE d) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ quadProdMajorant x0 y0 (v i) (v j)) := by
  simp only [quadProdMajorant_def]
  exact contDiff_const.mul (((((cdC i).add (cdC j)).pow 2).sub
    (contDiff_const.mul ((cdC i).sub (cdC j)))).add contDiff_const)
private lemma cdNQP (x0 y0 : ℝ) (i j : ιSE d) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ negQuadProdMajorant x0 y0 (v i) (v j)) := by
  simp only [negQuadProdMajorant_def]
  exact contDiff_const.mul (((((cdC i).sub (cdC j)).pow 2).sub
    (contDiff_const.mul ((cdC i).add (cdC j)))).add contDiff_const)

private lemma fderiv_eq_of_le_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀)
    (hfg : g ≤ᶠ[𝓝 x₀] f) (heq : g x₀ = f x₀) : fderiv ℝ g x₀ = fderiv ℝ f x₀ := by
  have hmin : IsLocalMin (fun x ↦ f x - g x) x₀ := hfg.mono fun x hx ↦ by
    change f x₀ - g x₀ ≤ f x - g x; rw [heq, sub_self]; linarith
  have h0 := hmin.fderiv_eq_zero; rw [fderiv_fun_sub hf hg, sub_eq_zero] at h0; exact h0.symm
private lemma fderiv_tan {v₀ : ιSE d → ℝ} {g u : (ιSE d → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g v₀) (hu : ContDiff ℝ ⊤ u) (hle : ∀ v, g v ≤ u v)
    (heq : g v₀ = u v₀) : fderiv ℝ g v₀ = fderiv ℝ u v₀ :=
  fderiv_eq_of_le_nhds (hu.differentiable (by simp) v₀) hg (Eventually.of_forall hle) heq
private lemma fderiv_qp {v₀ : ιSE d → ℝ} {x0 y0 : ℝ} {i j k : ιSE d}
    (hg : DifferentiableAt ℝ (fun v ↦ v k - quadProdMajorant x0 y0 (v i) (v j)) v₀)
    (hx0 : v₀ i = x0) (hy0 : v₀ j = y0) :
    fderiv ℝ (fun v ↦ v k - quadProdMajorant x0 y0 (v i) (v j)) v₀ =
      fderiv ℝ (fun v ↦ v k - v i * v j) v₀ :=
  fderiv_tan hg ((cdC k).sub ((cdC i).mul (cdC j)))
    (fun v ↦ by linarith [mul_le_quadProdMajorant x0 y0 (v i) (v j)])
    (by simp only [hx0, hy0, quadProdMajorant_self])
private lemma fderiv_lr_sub {num den : (ιSE d → ℝ) → ℝ} {v₀ : ιSE d → ℝ}
    (idx : ιSE d) (hnum : ContDiff ℝ ⊤ num) (hden : ContDiff ℝ ⊤ den) (hpos0 : 0 < den v₀) :
    DifferentiableAt ℝ
        (fun v ↦ prelogFactor d * Real.logb 2 (1 + (num v) ^ 2 / den v) - v idx) v₀ ∧
      fderiv ℝ (fun v ↦ (prelogFactor d / Real.log 2) *
          logRatioMinorant (num v₀) (den v₀) (num v) (den v) - v idx) v₀ =
        fderiv ℝ (fun v ↦ prelogFactor d * Real.logb 2 (1 + (num v) ^ 2 / den v) - v idx) v₀ := by
  have hcd : ContDiff ℝ ⊤ (fun v ↦ (prelogFactor d / Real.log 2) *
      logRatioMinorant (num v₀) (den v₀) (num v) (den v) - v idx) :=
    (contDiff_const.mul (cdLR (num v₀) (den v₀) hnum hden)).sub (cdC idx)
  have hlogArg : 0 < 1 + (num v₀) ^ 2 / den v₀ := by positivity
  have hdiv : DifferentiableAt ℝ (fun v ↦ (num v) ^ 2 / den v) v₀ := by
    simpa only [div_eq_mul_inv] using ((hnum.differentiable (by simp) v₀).fun_pow 2).fun_mul
      ((hden.differentiable (by simp) v₀).fun_inv hpos0.ne')
  have hlog : DifferentiableAt ℝ (fun v ↦ prelogFactor d *
      Real.logb 2 (1 + (num v) ^ 2 / den v)) v₀ := by
    simpa only [Real.logb, div_eq_mul_inv] using
      ((((differentiableAt_const (1 : ℝ)).fun_add hdiv).log hlogArg.ne').fun_mul
        (differentiableAt_const (Real.log 2)⁻¹)).const_mul (prelogFactor d)
  have hdiff := hlog.sub ((cdC idx).differentiable (by simp) v₀)
  refine ⟨hdiff, fderiv_eq_of_le_nhds hdiff (hcd.differentiable (by simp) v₀)
    ((hden.continuous.continuousAt.eventually (Ioi_mem_nhds hpos0)).mono fun v hv ↦ ?_) ?_⟩
  · simp only [sub_le_sub_iff_right]; exact logRatio_le_logb hpos0 hv
  · simp only [logRatioMinorant_self hpos0, Real.logb]; ring

private lemma cd_ineq (c : ChannelStatistics d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p0 : SEPenaltyPoint d) (j : ιSEIneq d) :
    ContDiff ℝ ⊤ ((seApproxNLP d c sUL sDL 0 p0).ineqCon j) := by
  rcases j with jl | jq
  · rcases jl with ((m | m | m | m) | ⟨m, k⟩ | (l | l) | (l | k) | (⟨m, l⟩ | ⟨m, l⟩)) | i <;>
      simp only [seApproxNLP, seLinIneqCon, Sum.elim_inl, Sum.elim_inr] <;>
      first | exact cdC _ | exact contDiff_const.sub (cdC _) |
        exact (cdC _).sub contDiff_const | exact (cdC _).add contDiff_const
  · rcases jq with (m | ⟨m, k⟩ | ⟨m, l⟩ | ⟨i, k⟩) |
        (l | k | ⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, i, l, k⟩) <;>
      simp only [seApproxNLP, Sum.elim_inl, Sum.elim_inr, seQuadFixedCon, seQuadApproxCon]
    · exact contDiff_const.sub (ContDiff.sum fun _ _ ↦ contDiff_const.mul ((cdC _).pow 2))
    · exact (cdC _).sub (contDiff_const.mul ((cdC _).pow 2))
    · exact (cdC _).sub ((cdC _).pow 2)
    · exact (cdC _).sub ((cdC _).pow 2)
    · rw [show (fun v ↦ ulSEMinorant d c p0.aux (fromSEVec v).aux l - v (iQU l)) = fun v ↦
        (prelogFactor d / Real.log 2) * logRatioMinorant (ulSurrogateNum c p0.aux l)
          (ulSurrogateDenom c p0.aux l) (ulSurrogateNum c (fromSEVec v).aux l)
          (ulSurrogateDenom c (fromSEVec v).aux l) - v (iQU l) by ext v; rw [ulSEMinorant_def]]
      exact (contDiff_const.mul (cdLR _ _ (contDiff_ulSurrogateNum c l)
        (contDiff_ulSurrogateDenom c l))).sub (cdC _)
    · rw [show (fun v ↦ dlSEMinorant d c p0.x (fromSEVec v).x k - v (iQD k)) = fun v ↦
        (prelogFactor d / Real.log 2) * logRatioMinorant (dlSignalStrength c p0.x k)
          (dlInterferencePlusNoise c p0.x k) (dlSignalStrength c (fromSEVec v).x k)
          (dlInterferencePlusNoise c (fromSEVec v).x k) - v (iQD k) by
        ext v; rw [dlSEMinorant_def]]
      exact (contDiff_const.mul (cdLR _ _ (contDiff_dlSignalStrength c k)
        (contDiff_dlInterferencePlusNoise c k))).sub (cdC _)
    · exact (((cdC _).pow 2).add (cdNQP _ _ _ _)).neg
    · exact (((cdQP _ _ _ _).sub (contDiff_const.mul (cdC _))).add contDiff_const).neg
    · exact ((cdC _).add (cdNQP _ _ _ _)).neg
    · exact (cdC _).sub (cdQP _ _ _ _)
    · exact (cdC _).sub (cdQP _ _ _ _)
    · exact (cdC _).sub (cdQP _ _ _ _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `modePenaltyMajorant` in `ιSE d → ℝ` (exported for EE). -/
theorem contDiff_modePenaltyMajorant (x0 : NAFDVariables d) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ modePenaltyMajorant x0 (fromSEVec v).x) := by
  simp only [modePenaltyMajorant_def, subSqMajorant_def, fromSEVec_a, fromSEVec_b]
  exact (ContDiff.sum fun _ _ ↦ ((cdC _).sub (contDiff_const.mul (cdC _))).add
    contDiff_const).add (ContDiff.sum fun _ _ ↦
      ((cdC _).sub (contDiff_const.mul (cdC _))).add contDiff_const)

/-- Exact first-derivative tangency of `modePenaltyMajorant` and `modePenalty` at `toSEVec p0`
(exported for EE). -/
theorem fderiv_modePenaltyMajorant_self (p0 : SEPenaltyPoint d) :
    fderiv ℝ (fun v : ιSE d → ℝ ↦ modePenaltyMajorant p0.x (fromSEVec v).x) (toSEVec p0) =
      fderiv ℝ (fun v : ιSE d → ℝ ↦ modePenalty (fromSEVec v).x) (toSEVec p0) := by
  have hp0v : fromSEVec (toSEVec p0) = p0 := fromSEVec_toSEVec p0
  exact (fderiv_tan (contDiff_modePenalty.differentiable (by simp) (toSEVec p0))
    (contDiff_modePenaltyMajorant p0.x) (fun v ↦ modePenalty_le_modePenaltyMajorant p0.x _)
    (by simp [hp0v, modePenaltyMajorant_self])).symm

/-- Smoothness, penalty-side differentiability, value coincidence, and derivative tangency for
every inequality constraint `j : ιSEIneq d` between `seApproxNLP` and `sePenaltyNLP` at
`toSEVec p0` (exported for EE). -/
theorem seApproxNLP_ineqCon_tangent {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} (lam : ℝ)
    {p0 : SEPenaltyPoint d} (hx0 : IsFeasibleRelaxedBase c p0.x)
    (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l) (j : ιSEIneq d) :
    ContDiff ℝ ⊤ ((seApproxNLP d c sUL sDL lam p0).ineqCon j) ∧
      DifferentiableAt ℝ ((sePenaltyNLP d c sUL sDL lam).ineqCon j) (toSEVec p0) ∧
      (seApproxNLP d c sUL sDL lam p0).ineqCon j (toSEVec p0) =
        (sePenaltyNLP d c sUL sDL lam).ineqCon j (toSEVec p0) ∧
      fderiv ℝ ((seApproxNLP d c sUL sDL lam p0).ineqCon j) (toSEVec p0) =
        fderiv ℝ ((sePenaltyNLP d c sUL sDL lam).ineqCon j) (toSEVec p0) := by
  let v₀ := toSEVec p0; have hp0v : fromSEVec v₀ = p0 := fromSEVec_toSEVec p0
  change ContDiff ℝ ⊤ ((seApproxNLP d c sUL sDL lam p0).ineqCon j) ∧
    DifferentiableAt ℝ ((sePenaltyNLP d c sUL sDL lam).ineqCon j) v₀ ∧
    (seApproxNLP d c sUL sDL lam p0).ineqCon j v₀ =
      (sePenaltyNLP d c sUL sDL lam).ineqCon j v₀ ∧
    fderiv ℝ ((seApproxNLP d c sUL sDL lam p0).ineqCon j) v₀ =
      fderiv ℝ ((sePenaltyNLP d c sUL sDL lam).ineqCon j) v₀
  have hB : ∀ m, v₀ (iB m) = p0.x.b m := fun m ↦ by rw [← fromSEVec_b v₀ m, hp0v]
  have hVs : ∀ l, v₀ (iVs l) = p0.x.varsigma l := fun l ↦ by
    rw [← fromSEVec_varsigma v₀ l, hp0v]
  have hOm : ∀ m l, v₀ (iOm m l) = p0.aux.omega m l := fun m l ↦ by
    rw [← fromSEVec_omega v₀ m l, hp0v]
  have hOB : ∀ m q, v₀ (iOB m q) = p0.aux.omegaBar m q := fun m q ↦ by
    rw [← fromSEVec_omegaBar v₀ m q, hp0v]
  have hAl : ∀ m l, v₀ (iAl m l) = p0.x.alpha m l := fun m l ↦ by
    rw [← fromSEVec_alpha v₀ m l, hp0v]
  have hAT : ∀ m l, v₀ (iAT m l) = p0.aux.alphaTilde m l := fun m l ↦ by
    rw [← fromSEVec_alphaTilde v₀ m l, hp0v]
  have hAH : ∀ m l, v₀ (iAH m l) = p0.aux.alphaHat m l := fun m l ↦ by
    rw [← fromSEVec_alphaHat v₀ m l, hp0v]
  have hEB : ∀ i k, v₀ (iEB i k) = p0.aux.etaBar i k := fun i k ↦ by
    rw [← fromSEVec_etaBar v₀ i k, hp0v]
  have hrel0 := (isFeasibleRelaxedBase_iff c p0.x).mp hx0
  have hcd : ContDiff ℝ ⊤ ((seApproxNLP d c sUL sDL lam p0).ineqCon j) := cd_ineq c sUL sDL p0 j
  have hg := hcd.differentiable (by simp) v₀
  rcases j with jl | jq
  · refine ⟨hcd, hg, rfl, rfl⟩
  · rcases jq with jf | ja
    · refine ⟨hcd, hg, rfl, rfl⟩
    · rcases ja with l | k | ⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, i, l, k⟩ <;>
        simp only [sePenaltyNLP, seApproxNLP, Sum.elim_inl, Sum.elim_inr,
          seQuadPenaltyCon, seQuadApproxCon] at hcd hg ⊢
      · obtain ⟨hdp, hdf⟩ := fderiv_lr_sub (v₀ := v₀) (iQU l) (contDiff_ulSurrogateNum c l)
          (contDiff_ulSurrogateDenom c l) (by simpa [hp0v] using hden0 l)
        refine ⟨hcd, ?_, ?_, ?_⟩
        · simpa only [ulSurrogateSE_def] using hdp
        · rw [hp0v, ulSEMinorant_self d c p0.aux hden0 l]
        · simpa only [ulSEMinorant_def, ulSurrogateSE_def, hp0v] using hdf
      · have hposk : 0 < dlInterferencePlusNoise c (fromSEVec v₀).x k := by
          simpa [hp0v] using dlInterferencePlusNoise_pos c p0.x
            (fun l ↦ (hrel0.2.2.2.2.2.1 l).1) k
        obtain ⟨hdp, hdf⟩ := fderiv_lr_sub (v₀ := v₀) (iQD k) (contDiff_dlSignalStrength c k)
          (contDiff_dlInterferencePlusNoise c k) hposk
        refine ⟨hcd, ?_, ?_, ?_⟩
        · simpa only [dlSE_def, dlSINR_def] using hdp
        · rw [hp0v, dlSEMinorant_self d c p0.x (fun l ↦ (hrel0.2.2.2.2.2.1 l).1) k]
        · simpa only [dlSEMinorant_def, dlSE_def, dlSINR_def, hp0v] using hdf
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            v (iB m) * v (iVs l) - (v (iOm m l)) ^ 2) :=
          ((cdC (iB m)).mul (cdC (iVs l))).sub ((cdC (iOm m l)).pow 2)
        have heq0 : -((v₀ (iOm m l)) ^ 2 + negQuadProdMajorant (p0.x.b m) (p0.x.varsigma l)
            (v₀ (iB m)) (v₀ (iVs l))) = v₀ (iB m) * v₀ (iVs l) - (v₀ (iOm m l)) ^ 2 := by
          rw [hB m, hVs l, negQuadProdMajorant_self]; ring
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0,
          fderiv_tan hg hcdp (fun v ↦ by
            linarith [neg_mul_le_negQuadProdMajorant (p0.x.b m) (p0.x.varsigma l)
              (v (iB m)) (v (iVs l))]) heq0⟩
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            (v (iOB m q)) ^ 2 - v (iB m) * v (iVs q)) :=
          ((cdC (iOB m q)).pow 2).sub ((cdC (iB m)).mul (cdC (iVs q)))
        have heq0 : -(quadProdMajorant (p0.x.b m) (p0.x.varsigma q) (v₀ (iB m)) (v₀ (iVs q)) -
            2 * p0.aux.omegaBar m q * v₀ (iOB m q) + (p0.aux.omegaBar m q) ^ 2) =
            (v₀ (iOB m q)) ^ 2 - v₀ (iB m) * v₀ (iVs q) := by
          rw [hB m, hVs q, hOB m q, quadProdMajorant_self]; ring
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0,
          fderiv_tan hg hcdp (fun v ↦ by
            have := sq_nonneg (v (iOB m q) - p0.aux.omegaBar m q)
            linarith [mul_le_quadProdMajorant (p0.x.b m) (p0.x.varsigma q)
              (v (iB m)) (v (iVs q))]) heq0⟩
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            v (iOm m l) * v (iAl m l) - v (iOT m l)) :=
          ((cdC (iOm m l)).mul (cdC (iAl m l))).sub (cdC (iOT m l))
        have heq0 : -(v₀ (iOT m l) + negQuadProdMajorant (p0.aux.omega m l) (p0.x.alpha m l)
            (v₀ (iOm m l)) (v₀ (iAl m l))) =
            v₀ (iOm m l) * v₀ (iAl m l) - v₀ (iOT m l) := by
          rw [hOm m l, hAl m l, negQuadProdMajorant_self]; ring
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0,
          fderiv_tan hg hcdp (fun v ↦ by
            linarith [neg_mul_le_negQuadProdMajorant (p0.aux.omega m l)
              (p0.x.alpha m l) (v (iOm m l)) (v (iAl m l))]) heq0⟩
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            v (iAH m l) - v (iB m) * v (iAT m l)) :=
          (cdC (iAH m l)).sub ((cdC (iB m)).mul (cdC (iAT m l)))
        have heq0 : v₀ (iAH m l) - quadProdMajorant (p0.x.b m) (p0.aux.alphaTilde m l)
            (v₀ (iB m)) (v₀ (iAT m l)) = v₀ (iAH m l) - v₀ (iB m) * v₀ (iAT m l) := by
          rw [hB m, hAT m l, quadProdMajorant_self]
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0, fderiv_qp hg (hB m) (hAT m l)⟩
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            v (iOH m l q) - v (iOB m q) * v (iAl m l)) :=
          (cdC (iOH m l q)).sub ((cdC (iOB m q)).mul (cdC (iAl m l)))
        have heq0 : v₀ (iOH m l q) - quadProdMajorant (p0.aux.omegaBar m q) (p0.x.alpha m l)
            (v₀ (iOB m q)) (v₀ (iAl m l)) = v₀ (iOH m l q) - v₀ (iOB m q) * v₀ (iAl m l) := by
          rw [hOB m q, hAl m l, quadProdMajorant_self]
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0, fderiv_qp hg (hOB m q) (hAl m l)⟩
      · have hcdp : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦
            v (iEH m i l k) - v (iAH m l) * v (iEB i k)) :=
          (cdC (iEH m i l k)).sub ((cdC (iAH m l)).mul (cdC (iEB i k)))
        have heq0 : v₀ (iEH m i l k) - quadProdMajorant (p0.aux.alphaHat m l) (p0.aux.etaBar i k)
            (v₀ (iAH m l)) (v₀ (iEB i k)) = v₀ (iEH m i l k) - v₀ (iAH m l) * v₀ (iEB i k) := by
          rw [hAH m l, hEB i k, quadProdMajorant_self]
        refine ⟨hcd, hcdp.differentiable (by simp) v₀, heq0, fderiv_qp hg (hAH m l) (hEB i k)⟩

/-- Algorithm 1 Fritz-John stationarity: any fixed point `p0` locally minimizing the convexified
surrogate program `(seApproxNLP d c sUL sDL lam p0)` is a normalized Fritz-John point of the
original penalized problem `(sePenaltyNLP d c sUL sDL lam)`. -/
theorem algorithm1_fixedPoint_isFritzJohnPoint {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {lam : ℝ} {p0 : SEPenaltyPoint d}
    (hp0 : IsFeasibleSERelax d c sUL sDL p0) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l)
    (hmin : IsLocalMinOn (fun v ↦ seApproxLagrangian d lam p0 (fromSEVec v))
      (seApproxNLP d c sUL sDL lam p0).feasibleSet (toSEVec p0)) :
    ∃ (yObj : ℝ) (yEq : Fin d.numAPs → ℝ) (yIneq : ιSEIneq d → ℝ),
      (sePenaltyNLP d c sUL sDL lam).IsFritzJohnPoint (toSEVec p0) yObj yEq yIneq := by
  let P := sePenaltyNLP d c sUL sDL lam; let P' := seApproxNLP d c sUL sDL lam p0
  let v₀ : ιSE d → ℝ := toSEVec p0
  have hrel0 := ((isFeasibleSERelax_iff d c sUL sDL p0).mp hp0).1
  have hx' : P'.IsFeasible v₀ := (mem_feasibleSet_seApproxNLP_iff c sUL sDL lam p0 v₀).mpr
    (by simpa [v₀] using self_isFeasibleSEApprox hp0 hden0)
  let linObj : (ιSE d → ℝ) → ℝ := fun v ↦ -(∑ l, v (iQU l)) - ∑ k, v (iQD k)
  have hlin_cd : ContDiff ℝ ⊤ linObj :=
    ((ContDiff.sum fun _ _ ↦ cdC _).neg).sub (ContDiff.sum fun _ _ ↦ cdC _)
  have hpenA_cd := contDiff_modePenaltyMajorant (d := d) p0.x
  have hObj_cd : ContDiff ℝ ⊤ P'.obj := by
    change ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ seApproxLagrangian d lam p0 (fromSEVec v))
    simp only [seApproxLagrangian_def, fromSEVec_qUL, fromSEVec_qDL]
    exact hlin_cd.add (contDiff_const.mul hpenA_cd)
  have hEq' : ∀ m, HasStrictFDerivAt (P'.eqCon m) (fderiv ℝ (P'.eqCon m) v₀) v₀ := fun m ↦ by
    have hcd : ContDiff ℝ ⊤ (P'.eqCon m) := by
      change ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ (fromSEVec v).x.a m + (fromSEVec v).x.b m - 1)
      simp only [fromSEVec_a, fromSEVec_b]
      exact ((cdC (iA m)).add (cdC (iB m))).sub contDiff_const
    exact (hcd.contDiffAt (x := v₀)).hasStrictFDerivAt_fderiv (by simp)
  have hTan := fun j : ιSEIneq d ↦
    seApproxNLP_ineqCon_tangent (sUL := sUL) (sDL := sDL) lam hrel0 hden0 j
  have hIneq' : ∀ j, DifferentiableAt ℝ (P'.ineqCon j) v₀ := fun j ↦
    (hTan j).1.differentiable (by simp) v₀
  have hObjDeriv : fderiv ℝ P'.obj v₀ = fderiv ℝ P.obj v₀ := by
    have hpen_diff := contDiff_modePenalty.differentiable (by simp) v₀
    have hpenA_diff := hpenA_cd.differentiable (by simp) v₀
    have hdiffL := hlin_cd.differentiable (by simp) v₀
    change fderiv ℝ (fun v ↦ seApproxLagrangian d lam p0 (fromSEVec v)) v₀ =
      fderiv ℝ (fun v ↦ sePenaltyLagrangian d lam (fromSEVec v)) v₀
    simp only [seApproxLagrangian_def, sePenaltyLagrangian_def, fromSEVec_qUL, fromSEVec_qDL]
    rw [fderiv_fun_add hdiffL (hpenA_diff.const_mul lam),
      fderiv_fun_add hdiffL (hpen_diff.const_mul lam),
      fderiv_const_mul hpenA_diff lam, fderiv_const_mul hpen_diff lam,
      fderiv_modePenaltyMajorant_self p0]
  exact Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_tangent_surrogate_min
    hx' hmin (hObj_cd.differentiable (by simp) v₀) hEq' hIneq' (fun _ ↦ rfl)
    (fun j ↦ (hTan j).2.2.1) hObjDeriv (fun _ ↦ rfl) (fun j ↦ (hTan j).2.2.2)

/-- Total QoS slack sum `z = \sum_\ell z_{\ul,\ell} + \sum_k z_{\dl,k}` in Remark 1. -/
def qosSlackSum (z : QoSSlackExtension d) : ℝ := (∑ l, z.zUL l) + (∑ k, z.zDL k)

theorem qosSlackSum_def (z : QoSSlackExtension d) :
    qosSlackSum z = (∑ l, z.zUL l) + (∑ k, z.zDL k) := by rfl

/-- Canonical nonnegative QoS slack realizing `sUL, sDL` for any point `p`. -/
def canonicalQoSSlack (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p : SEPenaltyPoint d) : QoSSlackExtension d where
  zUL l := max 0 (sUL l - p.qUL l)
  zDL k := max 0 (sDL k - p.qDL k)

/-- Existence of a starting feasible point for the QoS-slack SCA subproblem
`\eqref{P:SE:equi:relax:approx:s}` regardless of how large `sUL, sDL` are (Remark 1). -/
theorem exists_qosSlack_isFeasibleSESlackApprox {c : ChannelStatistics d}
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) {p0 : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hnn0 : IsNonnegAux p0.aux)
    (haux0 : IsUplinkAuxFeasible p0.x p0.aux) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l) :
    ∃ (qUL : Fin d.numULUsers → ℝ) (qDL : Fin d.numDLUsers → ℝ) (z : QoSSlackExtension d),
      let p : SEPenaltyPoint d := { p0 with qUL := qUL, qDL := qDL }
      IsFeasibleSESlackApprox d c sUL sDL p0 p z ∧
        IsFeasibleSESlackApprox d c sUL sDL p p z := by
  let p : SEPenaltyPoint d := { p0 with qUL := ulSurrogateSE d c p0.aux, qDL := dlSE d c p0.x }
  let z := canonicalQoSSlack sUL sDL p
  have hrel0 := (isFeasibleRelaxedBase_iff c p0.x).mp hx0
  have hbase : IsFeasibleSEApproxBase d c p0 p :=
    (isFeasibleSEApproxBase_iff d c p0 p).mpr ⟨hx0, hnn0, self_uplinkAuxApprox haux0,
      fun k ↦ by rw [dlSEMinorant_self d c p0.x (fun l ↦ (hrel0.2.2.2.2.2.1 l).1) k],
      fun l ↦ by rw [ulSEMinorant_self d c p0.aux hden0 l]⟩
  have hqU : ∀ l, p.qUL l + z.zUL l ≥ sUL l := fun l ↦ by
    dsimp [z, canonicalQoSSlack]; linarith [le_max_right (0 : ℝ) (sUL l - p.qUL l)]
  have hqD : ∀ k, p.qDL k + z.zDL k ≥ sDL k := fun k ↦ by
    dsimp [z, canonicalQoSSlack]; linarith [le_max_right (0 : ℝ) (sDL k - p.qDL k)]
  exact ⟨ulSurrogateSE d c p0.aux, dlSE d c p0.x, z,
    (isFeasibleSESlackApprox_iff d c sUL sDL p0 p z).mpr
      ⟨hbase, hqU, hqD, fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩,
    (isFeasibleSESlackApprox_iff d c sUL sDL p p z).mpr
      ⟨(isFeasibleSEApproxBase_iff d c p p).mpr ((isFeasibleSEApproxBase_iff d c p0 p).mp hbase),
        hqU, hqD, fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩⟩

/-- Convexity of the QoS-slack SCA feasible set `\widehat{\mathcal{F}}_s` in Remark 1. -/
theorem convex_isFeasibleSESlackApprox {c : ChannelStatistics d}
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) {p0 : SEPenaltyPoint d}
    (hx0 : IsFeasibleRelaxedBase c p0.x) (hden0 : ∀ l, 0 < ulSurrogateDenom c p0.aux l) :
    Convex ℝ {w : (ιSE d → ℝ) × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ) |
      IsFeasibleSESlackApprox d c sUL sDL p0 (fromSEVec w.1) ⟨w.2.1, w.2.2⟩} := by
  let W := (ιSE d → ℝ) × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ)
  let pV : W →ₗ[ℝ] (ιSE d → ℝ) := LinearMap.fst ℝ _ _
  let pZU : W →ₗ[ℝ] (Fin d.numULUsers → ℝ) := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let pZD : W →ₗ[ℝ] (Fin d.numDLUsers → ℝ) := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)
  have h1 := (convex_isFeasibleSEApproxBase hx0 hden0).linear_preimage pV
  have h2 := convex_iInter fun l ↦
    convex_halfSpace_ge ((cLM (iQU l)).comp pV + (LinearMap.proj l).comp pZU).isLinear (sUL l)
  have h3 := convex_iInter fun k ↦
    convex_halfSpace_ge ((cLM (iQD k)).comp pV + (LinearMap.proj k).comp pZD).isLinear (sDL k)
  have h4 := convex_iInter fun l ↦ convex_halfSpace_ge ((LinearMap.proj l).comp pZU).isLinear 0
  have h5 := convex_iInter fun k ↦ convex_halfSpace_ge ((LinearMap.proj k).comp pZD).isLinear 0
  refine cvx_set _ ((((h1.inter h2).inter h3).inter h4).inter h5) fun w ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, cLM,
    isFeasibleSESlackApprox_iff, fromSEVec_qUL, fromSEVec_qDL, ge_iff_le, and_assoc]; rfl

/-- Zero-slack equivalence: `IsFeasibleSESlackApprox ... ⟨0, 0⟩ ↔ IsFeasibleSEApprox`. -/
theorem isFeasibleSESlackApprox_zero_iff {c : ChannelStatistics d}
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (p0 p : SEPenaltyPoint d) :
    IsFeasibleSESlackApprox d c sUL sDL p0 p ⟨0, 0⟩ ↔ IsFeasibleSEApprox d c sUL sDL p0 p := by
  rw [isFeasibleSESlackApprox_iff, isFeasibleSEApprox_iff]
  simp only [Pi.zero_apply, add_zero, le_refl, implies_true, and_true]

/-- Exact linear constraint count `A_l^{SE}` of `seApproxNLP` when `K_u = K_d = K` (exported
for EE). -/
theorem card_ιSELinIneq {K : ℕ} (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (Fin d.numAPs ⊕ ιSELinIneq d) =
      5 * d.numAPs + 4 * K + 9 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 := by
  dsimp only [ιSELinIneq, ιSELinPrimary]
  rw [Fintype.card_sum, Fintype.card_sum, card_ιUplinkAux hKu hKd]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hKu, hKd]
  ring

/-- Exact quadratic/nonlinear constraint count `A_q^{SE}` of `seApproxNLP` when `K_u = K_d = K`
(exported for EE). -/
theorem card_ιSEQuadIneq {K : ℕ} (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιSEQuadIneq d) =
      d.numAPs + 2 * K + 7 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 := by
  dsimp only [ιSEQuadIneq, ιSEQuadFixed, ιSEQuadApprox]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hKu, hKd]
  ring

/-- Exact variable, linear constraint, and quadratic/nonlinear constraint counts of
`seApproxNLP` when `K_u = K_d = K` (matching `A_l` and `A_q` in Section III-B2 exactly, while
noting the `8MK` vs. `9MK` variable-count offset in `card_ιSE`). -/
theorem algorithm1_constraint_counts (d : CellFreeDimensions) {K : ℕ}
    (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιSE d) =
        2 * d.numAPs + 3 * K + 8 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 ∧
      Fintype.card (Fin d.numAPs ⊕ ιSELinIneq d) =
        5 * d.numAPs + 4 * K + 9 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 ∧
      Fintype.card (ιSEQuadIneq d) =
        d.numAPs + 2 * K + 7 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 :=
  ⟨card_ιSE hKu hKd, card_ιSELinIneq hKu hKd, card_ιSEQuadIneq hKu hKd⟩

end FritzJohnAndRemark1

end

end Papers.arxiv_2304_07161
