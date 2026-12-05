module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.ChainVariation
public import PaperLib.Analysis.BoundedVariation.Helly.Selection

/-!
# Metric Selection Representation and Local Constancy on Graph Interior

This module establishes the metric selection representation results from Section 2.3 and the
interior local constancy lemma from Section 3 of Berdysheva, Dyn, Farkhi, and Mokhov:

- Construction of finite partitions containing a prescribed point $x^* \in [a, b]$ with vanishing
  mesh norm, and splicing of left and right partitions at an interior point $x^* \in (a, b)$.
- Pointwise limits of chain functions along partitions with vanishing mesh norm belong to
  $\mathcal{S}(F)$ (`tendsto_chainFunc_isMetricSelection`).
- Existence of a metric selection $s \in \mathcal{S}(F)$ passing through any prescribed graph
  point $(x^*, y^*) \in \mathrm{Graph}(F)$ (`result_metSel_throughAnyPoint`), yielding the
  pointwise selection representation $F(x) = \{s(x) : s \in \mathcal{S}(F)\}$ (`corol_repres_F`).
- Local constancy and continuity of every metric selection passing through an interior point of
  $\mathrm{Graph}(F)$ (`lemma_contin`).

## Main declarations

- `Papers.«arxiv-2304.12375».tendsto_chainFunc_isMetricSelection`
- `Papers.«arxiv-2304.12375».result_metSel_throughAnyPoint`,
  `Papers.«arxiv-2304.12375».corol_repres_F`
- `Papers.«arxiv-2304.12375».lemma_contin`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Result (`\label{Result_MetSel_ThroughAnyPoint_Repres}`): `result_metSel_throughAnyPoint`
  - Corollary (`\label{Corol_Repres_F}`): `corol_repres_F`
  - Lemma (`\label{lemma_contin}`): `lemma_contin`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Partition Builders and Splicing -/

section Partitions

/-- Uniform partition of $[a, b]$ into $k + 1$ subintervals. -/
def uniformPartition (a b : ℝ) (hab : a < b) (k : ℕ) : Partition a b where
  n := k + 1
  n_pos := Nat.succ_pos k
  pts i := a + (i.1 : ℝ) * ((b - a) / (k + 1 : ℝ))
  strictMono i j hij := by
    have hstep : 0 < (b - a) / (k + 1 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep) a
  left_eq := by simp
  right_eq := by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ hk]
    ring

lemma mesh_uniformPartition_le (a b : ℝ) (hab : a < b) (k : ℕ) :
    mesh (uniformPartition a b hab k) ≤ (b - a) / (k + 1 : ℝ) := by
  rw [mesh_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  dsimp [uniformPartition]
  push_cast
  linarith [show (a + ((i.1 : ℝ) + 1) * ((b - a) / ((k : ℝ) + 1))) -
      (a + (i.1 : ℝ) * ((b - a) / ((k : ℝ) + 1))) = (b - a) / ((k : ℝ) + 1) by ring]

/-- Partition of $[a, b]$ splitting $[a, x^*]$ and $[x^*, b]$ each into $k + 1$ subintervals
when $a < x^* < b$. -/
def splitPartition (a b xstar : ℝ) (hax : a < xstar) (hxb : xstar < b) (k : ℕ) :
    Partition a b where
  n := (k + 1) + (k + 1)
  n_pos := by omega
  pts i :=
    if i.1 ≤ k + 1 then
      a + (i.1 : ℝ) * ((xstar - a) / (k + 1 : ℝ))
    else
      xstar + ((i.1 - (k + 1) : ℕ) : ℝ) * ((b - xstar) / (k + 1 : ℝ))
  strictMono i j hij := by
    have hstep1 : 0 < (xstar - a) / (k + 1 : ℝ) := div_pos (sub_pos.mpr hax) (by positivity)
    have hstep2 : 0 < (b - xstar) / (k + 1 : ℝ) := div_pos (sub_pos.mpr hxb) (by positivity)
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hmid : a + (k + 1 : ℝ) * ((xstar - a) / (k + 1 : ℝ)) = xstar := by
      rw [mul_div_cancel₀ _ hk]
      ring
    by_cases hj : j.1 ≤ k + 1
    · have hi : i.1 ≤ k + 1 := (Nat.lt_of_lt_of_le hij hj).le
      simp only [ite_eq_left hi, ite_eq_left hj]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep1) a
    · by_cases hi : i.1 ≤ k + 1
      · simp only [ite_eq_left hi, ite_eq_right hj]
        have hi_cast : (i.1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hi
        have hle : a + (i.1 : ℝ) * ((xstar - a) / (k + 1 : ℝ)) ≤ xstar :=
          (add_le_add_right (mul_le_mul_of_nonneg_right hi_cast hstep1.le) a).trans_eq hmid
        have hpos : 0 < ((j.1 - (k + 1) : ℕ) : ℝ) * ((b - xstar) / (k + 1 : ℝ)) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hstep2
        linarith
      · simp only [ite_eq_right hi, ite_eq_right hj]
        have hsub : i.1 - (k + 1) < j.1 - (k + 1) := by omega
        exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hsub) hstep2) xstar
  left_eq := by simp
  right_eq := by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hgt : ¬ ((k + 1) + (k + 1) ≤ k + 1) := by omega
    simp only [Fin.val_last, ite_eq_right hgt, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ hk]
    ring

lemma pts_splitPartition_mid (a b xstar : ℝ) (hax : a < xstar) (hxb : xstar < b) (k : ℕ) :
    (splitPartition a b xstar hax hxb k).pts ⟨k + 1, by dsimp [splitPartition]; omega⟩ = xstar := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  dsimp [splitPartition]
  simp only [ite_eq_left (le_refl (k + 1)), Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel₀ _ hk]
  ring

lemma mesh_splitPartition_le (a b xstar : ℝ) (hax : a < xstar) (hxb : xstar < b) (k : ℕ) :
    mesh (splitPartition a b xstar hax hxb k) ≤ (b - a) / (k + 1 : ℝ) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hmid : a + ((k : ℝ) + 1) * ((xstar - a) / ((k : ℝ) + 1)) = xstar := by
    rw [mul_div_cancel₀ _ hk]
    ring
  rw [mesh_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  dsimp [splitPartition]
  by_cases hi1 : i.1 + 1 ≤ k + 1
  · have hi0 : i.1 ≤ k + 1 := by omega
    simp only [ite_eq_left hi1, ite_eq_left hi0, Nat.cast_add, Nat.cast_one]
    have hdiff : (a + ((i.1 : ℝ) + 1) * ((xstar - a) / ((k : ℝ) + 1))) -
        (a + (i.1 : ℝ) * ((xstar - a) / ((k : ℝ) + 1))) = (xstar - a) / ((k : ℝ) + 1) := by ring
    rw [hdiff]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · by_cases hi0 : i.1 ≤ k + 1
    · have hieq : i.1 = k + 1 := by omega
      simp only [hieq, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, one_mul]
      rw [ite_eq_right (by omega), ite_eq_left (le_refl _), hmid]
      have hdiff : (xstar + (b - xstar) / ((k : ℝ) + 1)) - xstar =
          (b - xstar) / ((k : ℝ) + 1) := by ring
      rw [hdiff]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · simp only [ite_eq_right hi1, ite_eq_right hi0]
      have hsub : ((i.1 + 1 - (k + 1) : ℕ) : ℝ) = ((i.1 - (k + 1) : ℕ) : ℝ) + 1 := by
        have : i.1 + 1 - (k + 1) = (i.1 - (k + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hsub]
      have hdiff : (xstar + (((i.1 - (k + 1) : ℕ) : ℝ) + 1) * ((b - xstar) / (k + 1 : ℝ))) -
          (xstar + ((i.1 - (k + 1) : ℕ) : ℝ) * ((b - xstar) / (k + 1 : ℝ))) =
          (b - xstar) / (k + 1 : ℝ) := by ring
      rw [hdiff]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Sequence of partitions of $[a, b]$ containing a given point $x^* \in [a, b]$ as a grid node
with mesh bounded by $(b - a) / (k + 1)$. -/
def partitionWithPoint (a b xstar : ℝ) (hab : a < b) (hx : xstar ∈ Icc a b) (k : ℕ) :
    Σ chi : Partition a b, {j : Fin (chi.n + 1) // chi.pts j = xstar} :=
  if h1 : xstar = a then
    ⟨uniformPartition a b hab k, ⟨0, by rw [(uniformPartition a b hab k).left_eq, h1]⟩⟩
  else if h2 : xstar = b then
    ⟨uniformPartition a b hab k, ⟨Fin.last _, by rw [(uniformPartition a b hab k).right_eq, h2]⟩⟩
  else
    have hax : a < xstar := lt_of_le_of_ne hx.1 (Ne.symm h1)
    have hxb : xstar < b := lt_of_le_of_ne hx.2 h2
    ⟨splitPartition a b xstar hax hxb k,
      ⟨⟨k + 1, by dsimp [splitPartition]; omega⟩, pts_splitPartition_mid a b xstar hax hxb k⟩⟩

lemma mesh_partitionWithPoint_le (a b xstar : ℝ) (hab : a < b) (hx : xstar ∈ Icc a b)
    (k : ℕ) :
    mesh (partitionWithPoint a b xstar hab hx k).1 ≤ (b - a) / (k + 1 : ℝ) := by
  dsimp only [partitionWithPoint]
  split_ifs with h1 h2
  · exact mesh_uniformPartition_le a b hab k
  · exact mesh_uniformPartition_le a b hab k
  · exact mesh_splitPartition_le a b xstar
      (lt_of_le_of_ne hx.1 (Ne.symm h1)) (lt_of_le_of_ne hx.2 h2) k

lemma tendsto_mesh_partitionWithPoint (a b xstar : ℝ) (hab : a < b) (hx : xstar ∈ Icc a b) :
    Tendsto (fun k ↦ mesh (partitionWithPoint a b xstar hab hx k).1) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ ?_) (mesh_partitionWithPoint_le a b xstar hab hx) ?_
  · let chi := (partitionWithPoint a b xstar hab hx k).1
    exact le_trans (sub_nonneg.mpr (chi.strictMono.monotone (Fin.castSucc_le_succ _)))
      (Finset.le_sup' (fun i : Fin chi.n ↦ chi.pts i.succ - chi.pts i.castSucc)
        (Finset.mem_univ ⟨0, chi.n_pos⟩))
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- Splicing the prefix $[a, x^*]$ of `chiL` and the suffix $[x^*, b]$ of `chiR` at an interior
point $x^* \in (a, b)$. -/
def splicePartition {a b xstar : ℝ} (chiL chiR : Partition a b)
    (jL : Fin (chiL.n + 1)) (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    (jR : Fin (chiR.n + 1)) (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar) :
    Partition a b where
  n := jL.1 + (chiR.n - jR.1)
  n_pos := by omega
  pts i :=
    if hi : i.1 ≤ jL.1 then
      chiL.pts ⟨i.1, by omega⟩
    else
      chiR.pts ⟨jR.1 + (i.1 - jL.1), by omega⟩
  strictMono i j hij := by
    by_cases hj : j.1 ≤ jL.1
    · have hi : i.1 ≤ jL.1 := (Nat.lt_of_lt_of_le hij hj).le
      simp only [dite_eq_left hi, dite_eq_left hj]
      exact chiL.strictMono (Fin.mk_lt_mk.mpr hij)
    · by_cases hi : i.1 ≤ jL.1
      · simp only [dite_eq_left hi, dite_eq_right hj]
        have hle : chiL.pts ⟨i.1, by omega⟩ ≤ xstar := by
          rw [← hjL_eq]
          exact chiL.strictMono.monotone (Fin.mk_le_mk.mpr hi)
        have hlt : xstar < chiR.pts ⟨jR.1 + (j.1 - jL.1), by omega⟩ := by
          rw [← hjR_eq]
          exact chiR.strictMono (Fin.mk_lt_mk.mpr (by omega))
        exact hle.trans_lt hlt
      · simp only [dite_eq_right hi, dite_eq_right hj]
        exact chiR.strictMono (Fin.mk_lt_mk.mpr (by omega))
  left_eq := (dite_eq_left (Nat.zero_le _)).trans chiL.left_eq
  right_eq := by
    have hgt : ¬ (jL.1 + (chiR.n - jR.1) ≤ jL.1) := by omega
    simp only [Fin.val_last, dite_eq_right hgt]
    have hidx : (⟨jR.1 + (jL.1 + (chiR.n - jR.1) - jL.1), by omega⟩ : Fin (chiR.n + 1)) =
        Fin.last chiR.n := by
      ext; dsimp; omega
    rw [hidx]
    exact chiR.right_eq

@[simp]
lemma splicePartition_n {a b xstar : ℝ} (chiL chiR : Partition a b)
    (jL : Fin (chiL.n + 1)) (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    (jR : Fin (chiR.n + 1)) (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar) :
    (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n =
      jL.1 + (chiR.n - jR.1) := by
  unfold splicePartition; rfl

lemma splicePartition_pts_le {a b xstar : ℝ} (chiL chiR : Partition a b)
    (jL : Fin (chiL.n + 1)) (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    (jR : Fin (chiR.n + 1)) (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar)
    (i : Fin ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n + 1))
    (hi : i.1 ≤ jL.1) :
    (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts i =
      chiL.pts ⟨i.1, by omega⟩ := dite_eq_left hi

lemma splicePartition_pts_gt {a b xstar : ℝ} (chiL chiR : Partition a b)
    (jL : Fin (chiL.n + 1)) (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    (jR : Fin (chiR.n + 1)) (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar)
    (i : Fin ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n + 1))
    (hi : ¬ i.1 ≤ jL.1) :
    (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts i =
      chiR.pts ⟨jR.1 + (i.1 - jL.1), by
        have : i.1 ≤ jL.1 + (chiR.n - jR.1) := Nat.le_of_lt_succ i.2
        omega⟩ := dite_eq_right hi

lemma mesh_splicePartition_le {a b xstar : ℝ} (chiL chiR : Partition a b)
    (jL : Fin (chiL.n + 1)) (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    (jR : Fin (chiR.n + 1)) (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar) :
    mesh (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq) ≤
      max (mesh chiL) (mesh chiR) := by
  rw [mesh_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hi_lt : i.1 < jL.1 + (chiR.n - jR.1) := i.2
  have hcs : i.castSucc.1 = i.1 := rfl
  have hsc : i.succ.1 = i.1 + 1 := rfl
  by_cases hi1 : i.1 + 1 ≤ jL.1
  · have hi0 : i.1 ≤ jL.1 := by omega
    rw [splicePartition_pts_le _ _ _ _ _ _ _ _ i.succ hi1,
      splicePartition_pts_le _ _ _ _ _ _ _ _ i.castSucc hi0]
    let idxL : Fin chiL.n := ⟨i.1, by omega⟩
    exact le_trans (Finset.le_sup'
        (fun m : Fin chiL.n ↦ chiL.pts m.succ - chiL.pts m.castSucc) (Finset.mem_univ idxL))
      (le_max_left _ _)
  · by_cases hi0 : i.1 ≤ jL.1
    · have hieq : i.1 = jL.1 := by omega
      rw [splicePartition_pts_gt _ _ _ _ _ _ _ _ i.succ hi1,
        splicePartition_pts_le _ _ _ _ _ _ _ _ i.castSucc hi0]
      have hidxL : (⟨i.castSucc.1, by omega⟩ : Fin (chiL.n + 1)) = jL := Fin.ext hieq
      let idxR : Fin chiR.n := ⟨jR.1, hjR_lt⟩
      have hidxR : (⟨jR.1 + (i.succ.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) = idxR.succ := by
        ext; dsimp [idxR]; omega
      have hcastR : idxR.castSucc = jR := Fin.ext rfl
      have hpts_eq : chiL.pts jL = chiR.pts idxR.castSucc :=
        hjL_eq.trans (hjR_eq.symm.trans (congrArg chiR.pts hcastR.symm))
      rw [hidxL, hpts_eq, hidxR]
      exact le_trans (Finset.le_sup'
          (fun m : Fin chiR.n ↦ chiR.pts m.succ - chiR.pts m.castSucc) (Finset.mem_univ idxR))
        (le_max_right _ _)
    · rw [splicePartition_pts_gt _ _ _ _ _ _ _ _ i.succ hi1,
        splicePartition_pts_gt _ _ _ _ _ _ _ _ i.castSucc hi0]
      let idxR : Fin chiR.n := ⟨jR.1 + (i.1 - jL.1), by omega⟩
      have hsucc : (⟨jR.1 + (i.succ.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) = idxR.succ := by
        ext; dsimp [idxR]; omega
      have hcast : (⟨jR.1 + (i.castSucc.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) =
          idxR.castSucc := rfl
      rw [hsucc, hcast]
      exact le_trans (Finset.le_sup'
          (fun m : Fin chiR.n ↦ chiR.pts m.succ - chiR.pts m.castSucc) (Finset.mem_univ idxR))
        (le_max_right _ _)

/-- Splicing two metric chains agreeing at $x^*$. -/
def spliceChain {E : Type*} {a b xstar : ℝ} {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} {hjL_pos : 0 < jL.1} {hjL_eq : chiL.pts jL = xstar}
    {jR : Fin (chiR.n + 1)} {hjR_lt : jR.1 < chiR.n} {hjR_eq : chiR.pts jR = xstar}
    (phiL : Fin (chiL.n + 1) → E) (phiR : Fin (chiR.n + 1) → E)
    (i : Fin ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n + 1)) : E :=
  if hi : i.1 ≤ jL.1 then
    phiL ⟨i.1, by omega⟩
  else
    phiR ⟨jR.1 + (i.1 - jL.1), by
      have : i.1 ≤ jL.1 + (chiR.n - jR.1) := Nat.le_of_lt_succ i.2
      omega⟩

lemma spliceChain_le {E : Type*} {a b xstar : ℝ} {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} {hjL_pos : 0 < jL.1} {hjL_eq : chiL.pts jL = xstar}
    {jR : Fin (chiR.n + 1)} {hjR_lt : jR.1 < chiR.n} {hjR_eq : chiR.pts jR = xstar}
    (phiL : Fin (chiL.n + 1) → E) (phiR : Fin (chiR.n + 1) → E)
    (i : Fin ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n + 1))
    (hi : i.1 ≤ jL.1) :
    spliceChain (hjL_pos := hjL_pos) (hjL_eq := hjL_eq) (hjR_lt := hjR_lt) (hjR_eq := hjR_eq)
      phiL phiR i = phiL ⟨i.1, by omega⟩ := dite_eq_left hi

lemma spliceChain_gt {E : Type*} {a b xstar : ℝ} {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} {hjL_pos : 0 < jL.1} {hjL_eq : chiL.pts jL = xstar}
    {jR : Fin (chiR.n + 1)} {hjR_lt : jR.1 < chiR.n} {hjR_eq : chiR.pts jR = xstar}
    (phiL : Fin (chiL.n + 1) → E) (phiR : Fin (chiR.n + 1) → E)
    (i : Fin ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n + 1))
    (hi : ¬ i.1 ≤ jL.1) :
    spliceChain (hjL_pos := hjL_pos) (hjL_eq := hjL_eq) (hjR_lt := hjR_lt) (hjR_eq := hjR_eq)
      phiL phiR i = phiR ⟨jR.1 + (i.1 - jL.1), by
        have : i.1 ≤ jL.1 + (chiR.n - jR.1) := Nat.le_of_lt_succ i.2
        omega⟩ := dite_eq_right hi

lemma isMetricChain_splice {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → NonemptyCompacts E} {a b xstar : ℝ}
    {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    {jR : Fin (chiR.n + 1)} (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar)
    {phiL : Fin (chiL.n + 1) → E} {phiR : Fin (chiR.n + 1) → E}
    (hchainL : isMetricChain (fun i ↦ F (chiL.pts i)) phiL)
    (hchainR : isMetricChain (fun i ↦ F (chiR.pts i)) phiR)
    (hagree : phiL jL = phiR jR) :
    isMetricChain
      (fun i ↦ F ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts i))
      (spliceChain (hjL_pos := hjL_pos) (hjL_eq := hjL_eq) (hjR_lt := hjR_lt) (hjR_eq := hjR_eq)
        phiL phiR) := by
  obtain ⟨hmemL, hpairL⟩ := isMetricChain_iff.mp hchainL
  obtain ⟨hmemR, hpairR⟩ := isMetricChain_iff.mp hchainR
  refine isMetricChain_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i.1 ≤ jL.1
    · rw [splicePartition_pts_le _ _ _ _ _ _ _ _ i hi, spliceChain_le _ _ i hi]
      exact hmemL _
    · rw [splicePartition_pts_gt _ _ _ _ _ _ _ _ i hi, spliceChain_gt _ _ i hi]
      exact hmemR _
  · have hi_lt : i.1 < jL.1 + (chiR.n - jR.1) := i.2
    have hcs : i.castSucc.1 = i.1 := rfl
    have hsc : i.succ.1 = i.1 + 1 := rfl
    by_cases hi1 : i.1 + 1 ≤ jL.1
    · have hi0 : i.1 ≤ jL.1 := by omega
      rw [splicePartition_pts_le _ _ _ _ _ _ _ _ i.castSucc hi0,
        splicePartition_pts_le _ _ _ _ _ _ _ _ i.succ hi1,
        spliceChain_le _ _ i.castSucc hi0, spliceChain_le _ _ i.succ hi1]
      exact hpairL ⟨i.1, by omega⟩
    · by_cases hi0 : i.1 ≤ jL.1
      · have hieq : i.1 = jL.1 := by omega
        rw [splicePartition_pts_le _ _ _ _ _ _ _ _ i.castSucc hi0,
          splicePartition_pts_gt _ _ _ _ _ _ _ _ i.succ hi1,
          spliceChain_le _ _ i.castSucc hi0, spliceChain_gt _ _ i.succ hi1]
        have hidxL : (⟨i.castSucc.1, by omega⟩ : Fin (chiL.n + 1)) = jL := Fin.ext hieq
        let idxR : Fin chiR.n := ⟨jR.1, hjR_lt⟩
        have hidxR : (⟨jR.1 + (i.succ.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) = idxR.succ := by
          ext; dsimp [idxR]; omega
        have hcastR : idxR.castSucc = jR := Fin.ext rfl
        have hpts_eq : chiL.pts jL = chiR.pts idxR.castSucc :=
          hjL_eq.trans (hjR_eq.symm.trans (congrArg chiR.pts hcastR.symm))
        have hphiR_eq : phiR jR = phiR idxR.castSucc := congrArg phiR hcastR.symm
        rw [hidxL, hpts_eq, hagree, hidxR]
        rw (occs := [1]) [hphiR_eq]
        exact hpairR idxR
      · rw [splicePartition_pts_gt _ _ _ _ _ _ _ _ i.castSucc hi0,
          splicePartition_pts_gt _ _ _ _ _ _ _ _ i.succ hi1,
          spliceChain_gt _ _ i.castSucc hi0, spliceChain_gt _ _ i.succ hi1]
        let idxR : Fin chiR.n := ⟨jR.1 + (i.1 - jL.1), by omega⟩
        have hsucc : (⟨jR.1 + (i.succ.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) = idxR.succ := by
          ext; dsimp [idxR]; omega
        have hcast : (⟨jR.1 + (i.castSucc.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) =
            idxR.castSucc := rfl
        rw [hsucc, hcast]
        exact hpairR idxR

lemma chainFunc_splice_lt {E : Type*} [NormedAddCommGroup E]
    {a b xstar : ℝ} {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    {jR : Fin (chiR.n + 1)} (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar)
    (phiL : Fin (chiL.n + 1) → E) (phiR : Fin (chiR.n + 1) → E)
    {t : ℝ} (ht : t ∈ Ico a xstar) :
    chainFunc (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq)
      (spliceChain (hjL_pos := hjL_pos) (hjL_eq := hjL_eq) (hjR_lt := hjR_lt) (hjR_eq := hjR_eq)
        phiL phiR) t = chainFunc chiL phiL t := by
  have hxb : t < b := by
    have hlt : chiR.pts jR < chiR.pts (Fin.last chiR.n) :=
      chiR.strictMono (Fin.mk_lt_mk.mpr hjR_lt)
    rw [hjR_eq, chiR.right_eq] at hlt
    exact ht.2.trans hlt
  obtain ⟨m, hm⟩ := exists_subinterval_of_mem_Ico chiL ht.1 hxb
  have hm_lt : m.1 < jL.1 := by
    by_contra hge
    have hle : xstar ≤ chiL.pts m.castSucc := by
      rw [← hjL_eq]
      exact chiL.strictMono.monotone (Fin.mk_le_mk.mpr (not_lt.mp hge))
    linarith [hm.1, ht.2]
  let mS : Fin (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n :=
    ⟨m.1, by dsimp [splicePartition]; omega⟩
  have hmS_mem : t ∈ Ico
      ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.castSucc)
      ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.succ) := by
    rw [splicePartition_pts_le _ _ _ _ _ _ _ _ mS.castSucc hm_lt.le,
      splicePartition_pts_le _ _ _ _ _ _ _ _ mS.succ (Nat.succ_le_of_lt hm_lt)]
    exact hm
  rw [chainFunc_of_mem_Ico _ _ mS hmS_mem, chainFunc_of_mem_Ico _ _ m hm,
    spliceChain_le _ _ mS.castSucc hm_lt.le]
  rfl

lemma chainFunc_splice_gt {E : Type*} [NormedAddCommGroup E]
    {a b xstar : ℝ} {chiL chiR : Partition a b}
    {jL : Fin (chiL.n + 1)} (hjL_pos : 0 < jL.1) (hjL_eq : chiL.pts jL = xstar)
    {jR : Fin (chiR.n + 1)} (hjR_lt : jR.1 < chiR.n) (hjR_eq : chiR.pts jR = xstar)
    (phiL : Fin (chiL.n + 1) → E) (phiR : Fin (chiR.n + 1) → E)
    (hagree : phiL jL = phiR jR)
    {t : ℝ} (ht : t ∈ Ioc xstar b) :
    chainFunc (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq)
      (spliceChain (hjL_pos := hjL_pos) (hjL_eq := hjL_eq) (hjR_lt := hjR_lt) (hjR_eq := hjR_eq)
        phiL phiR) t = chainFunc chiR phiR t := by
  have ha_lt : a < t := by
    have hlt : chiL.pts 0 < chiL.pts jL := chiL.strictMono (Fin.mk_lt_mk.mpr hjL_pos)
    rw [chiL.left_eq, hjL_eq] at hlt
    exact hlt.trans ht.1
  have hab : a ≤ b := ha_lt.le.trans ht.2
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · rw [htb_eq, chainFunc_right hab, chainFunc_right hab]
    have hgt : ¬ ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n ≤ jL.1) := by
      dsimp [splicePartition]; omega
    rw [spliceChain_gt _ _ (Fin.last _) hgt]
    have hidx : (⟨jR.1 + ((Fin.last
          (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n).1 - jL.1),
        by dsimp [splicePartition]; omega⟩ : Fin (chiR.n + 1)) = Fin.last chiR.n := by
      ext; dsimp [splicePartition]; omega
    rw [hidx]
  · obtain ⟨m, hm⟩ := exists_subinterval_of_mem_Ico chiR ha_lt.le htb
    have hm_ge : jR.1 ≤ m.1 := by
      by_contra hlt
      have hle : chiR.pts m.succ ≤ xstar := by
        rw [← hjR_eq]
        exact chiR.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hlt)))
      linarith [hm.2, ht.1]
    let mS : Fin (splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).n :=
      ⟨jL.1 + (m.1 - jR.1), by dsimp [splicePartition]; omega⟩
    have hmS_val : mS.1 = jL.1 + (m.1 - jR.1) := rfl
    have hcs : mS.castSucc.1 = jL.1 + (m.1 - jR.1) := hmS_val
    have hsc : mS.succ.1 = jL.1 + (m.1 - jR.1) + 1 := congrArg (· + 1) hmS_val
    have hgt1 : ¬ (mS.succ.1 ≤ jL.1) := by omega
    have hidx1 : (⟨jR.1 + (mS.succ.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) = m.succ := by
      ext; simp only [Fin.val_succ]; omega
    rcases eq_or_lt_of_le hm_ge with hmeq | hm_gt
    · have hle0 : mS.castSucc.1 ≤ jL.1 := by omega
      have hidxL : (⟨mS.castSucc.1, by omega⟩ : Fin (chiL.n + 1)) = jL :=
        Fin.ext (by dsimp; omega)
      have hidxR : m.castSucc = jR := Fin.ext hmeq.symm
      have hpts_eq : chiL.pts jL = chiR.pts m.castSucc :=
        hjL_eq.trans (hjR_eq.symm.trans (congrArg chiR.pts hidxR.symm))
      have hmS_mem : t ∈ Ico
          ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.castSucc)
          ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.succ) := by
        rw [splicePartition_pts_le _ _ _ _ _ _ _ _ mS.castSucc hle0,
          splicePartition_pts_gt _ _ _ _ _ _ _ _ mS.succ hgt1,
          hidxL, hpts_eq, hidx1]
        exact hm
      rw [chainFunc_of_mem_Ico _ _ mS hmS_mem, chainFunc_of_mem_Ico _ _ m hm,
        spliceChain_le _ _ mS.castSucc hle0, hidxL, hagree, hidxR]
    · have hgt0 : ¬ (mS.castSucc.1 ≤ jL.1) := by omega
      have hidx0 : (⟨jR.1 + (mS.castSucc.1 - jL.1), by omega⟩ : Fin (chiR.n + 1)) =
          m.castSucc := by
        ext; simp only [Fin.val_castSucc]; omega
      have hmS_mem : t ∈ Ico
          ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.castSucc)
          ((splicePartition chiL chiR jL hjL_pos hjL_eq jR hjR_lt hjR_eq).pts mS.succ) := by
        rw [splicePartition_pts_gt _ _ _ _ _ _ _ _ mS.castSucc hgt0,
          splicePartition_pts_gt _ _ _ _ _ _ _ _ mS.succ hgt1,
          hidx0, hidx1]
        exact hm
      rw [chainFunc_of_mem_Ico _ _ mS hmS_mem, chainFunc_of_mem_Ico _ _ m hm,
        spliceChain_gt _ _ mS.castSucc hgt0, hidx0]

end Partitions

/-! ### Pointwise Limits of Chain Functions and Representation of $F$ -/

section Representation

variable {E : Type*} [NormedAddCommGroup E]

/-- Any pointwise limit on $[a, b]$ of chain functions of $F \in \mathcal{F}[a, b]$ along
partitions with vanishing mesh norm is a metric selection of $F$. -/
theorem tendsto_chainFunc_isMetricSelection {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hF : IsInClassF F a b) {chi : ℕ → Partition a b}
    {phi : ∀ k, Fin ((chi k).n + 1) → E}
    (hchain : ∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k))
    (hmesh : Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0))
    {s : ℝ → E}
    (hconv : ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x))) :
    IsMetricSelection F a b s := by
  refine isMetricSelection_iff.mpr
    ⟨isSelection_iff.mpr fun x hx ↦ ?_, chi, phi, hchain, hmesh, hconv⟩
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · subst hxb_eq
    refine (F x).isCompact.isClosed.mem_of_tendsto (hconv x hx) (Eventually.of_forall fun k ↦ ?_)
    rw [chainFunc_right hF.1.le]
    have hlast := (chi k).right_eq
    have hm := (isMetricChain_iff.mp (hchain k)).1 (Fin.last (chi k).n)
    rwa [hlast] at hm
  · have hex : ∀ k, ∃ i : Fin (chi k).n,
        x ∈ Ico ((chi k).pts i.castSucc) ((chi k).pts i.succ) := fun k ↦
      exists_subinterval_of_mem_Ico (chi k) hx.1 hxb
    choose idx hidx using hex
    let t : ℕ → ℝ := fun k ↦ (chi k).pts (idx k).castSucc
    have ht_lim : Tendsto t atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmesh eps heps
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : t k ≤ x := (hidx k).1
      have hgt : x - t k ≤ mesh (chi k) := by
        have h1 : x ≤ (chi k).pts (idx k).succ := (hidx k).2.le
        have h2 : (chi k).pts (idx k).succ - (chi k).pts (idx k).castSucc ≤ mesh (chi k) :=
          Finset.le_sup'
            (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
            (Finset.mem_univ (idx k))
        dsimp [t]; linarith
      have hmesh_nonneg : 0 ≤ mesh (chi k) :=
        le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
      have hmk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hmk
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      linarith
    have hgraph_mem : ∀ k, (t k, chainFunc (chi k) (phi k) x) ∈ svfGraph F a b := by
      intro k
      refine mem_svfGraph_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
      · have h0 := (chi k).strictMono.monotone (Fin.zero_le (idx k).castSucc)
        rwa [(chi k).left_eq] at h0
      · exact (hidx k).1.trans hxb.le
      · rw [chainFunc_of_mem_Ico (chi k) (phi k) (idx k) (hidx k)]
        exact (isMetricChain_iff.mp (hchain k)).1 (idx k).castSucc
    have hpair_lim : Tendsto (fun k ↦ (t k, chainFunc (chi k) (phi k) x)) atTop (𝓝 (x, s x)) :=
      ht_lim.prodMk_nhds (hconv x hx)
    exact (mem_svfGraph_iff.mp
      (hF.2.2.isClosed.mem_of_tendsto hpair_lim (Eventually.of_forall hgraph_mem))).2

/-- Existence of a metric selection passing through any prescribed point of $\mathrm{Graph}(F)$
(`Result_MetSel_ThroughAnyPoint_Repres`, first part). -/
theorem result_metSel_throughAnyPoint [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hF : IsInClassF F a b) {p : ℝ × E} (hp : p ∈ svfGraph F a b) :
    ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s p.1 = p.2 := by
  obtain ⟨hxab, hyp⟩ := mem_svfGraph_iff.mp hp
  let P := fun k ↦ partitionWithPoint a b p.1 hF.1 hxab k
  let chi : ℕ → Partition a b := fun k ↦ (P k).1
  let j : ∀ k, Fin ((chi k).n + 1) := fun k ↦ (P k).2.1
  have hj_eq : ∀ k, (chi k).pts (j k) = p.1 := fun k ↦ (P k).2.2
  have hchain_ex : ∀ k, ∃ phi : Fin ((chi k).n + 1) → E,
      isMetricChain (fun i ↦ F ((chi k).pts i)) phi ∧ phi (j k) = p.2 := fun k ↦
    exists_metricChain_through (fun i ↦ F ((chi k).pts i)) (j k) (hj_eq k ▸ hyp)
  choose phi hchain hphi_j using hchain_ex
  let c : ℕ → ℝ → E := fun k ↦ chainFunc (chi k) (phi k)
  have hbound_a : ∀ k, ‖c k a‖ ≤ setNorm (F a) := by
    intro k
    have h0 := (chi k).left_eq
    have ha_eq : c k a = phi k 0 := by
      calc
        c k a = chainFunc (chi k) (phi k) ((chi k).pts 0) := by rw [h0]
        _ = phi k 0 := chainFunc_pts (chi k) (phi k) 0
    rw [ha_eq, setNorm_def]
    have hmem_a : phi k 0 ∈ (F a : Set E) := by
      have hm := (isMetricChain_iff.mp (hchain k)).1 0
      rwa [h0] at hm
    have hfin : Metric.hausdorffEDist (F a : Set E) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F a).nonempty (singleton_nonempty 0) (F a).isCompact.isBounded
        isCompact_singleton.isBounded
    calc
      ‖phi k 0‖ = dist (phi k 0) 0 := (dist_zero_right _).symm
      _ = Metric.infDist (phi k 0) {0} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist (F a : Set E) {0} :=
        Metric.infDist_le_hausdorffDist_of_mem hmem_a hfin
  obtain ⟨V, hV⟩ := WithTop.ne_top_iff_exists.mp hF.2.1
  have hevar_le : ∀ k, eVariationOn (c k) (Icc a b) ≤ V := by
    intro k
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn (c k) (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rw [h0, hn, ← hV] at hstep
    exact hstep
  obtain ⟨ψ, s, hψ_mono, -, hconv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc hbound_a hevar_le
  have hs_met : IsMetricSelection F a b s :=
    tendsto_chainFunc_isMetricSelection hF (fun m ↦ hchain (ψ m))
      ((tendsto_mesh_partitionWithPoint a b p.1 hF.1 hxab).comp hψ_mono.tendsto_atTop) hconv
  have hs_val : s p.1 = p.2 := by
    have hconst : (fun m ↦ c (ψ m) p.1) = fun _ ↦ p.2 := by
      ext m
      dsimp [c]
      rw [← hj_eq (ψ m), chainFunc_pts, hphi_j (ψ m)]
    have hlim := hconv p.1 hxab
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨s, hs_met, hs_val⟩

/-- Pointwise representation of a set-valued function $F \in \mathcal{F}[a, b]$ by its metric
selections (`Corol_Repres_F`): $F(x) = \{s(x) : s \in \mathcal{S}(F)\}$ for every $x \in [a, b]$. -/
theorem corol_repres_F [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b x : ℝ}
    (hF : IsInClassF F a b) (hx : x ∈ Icc a b) :
    (F x : Set E) = {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s x = y} := by
  ext y
  simp only [mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨s, hs, hsy⟩ ↦ hsy ▸ (isSelection_iff.mp hs.1) x hx⟩
  exact result_metSel_throughAnyPoint hF (mem_svfGraph_iff (p := (x, y)).mpr ⟨hx, hy⟩)

end Representation

/-! ### Local Constancy Through Interior Points of $\mathrm{Graph}(F)$ -/

section InteriorGraph

variable {E : Type*} [NormedAddCommGroup E]

/-- In a normed space, if $A$ and $B$ contain an open ball $\mathrm{ball}(y_0, r)$, then
any metric pair $(z_1, z_2) \in \Pi(A, B)$ with $z_1 \in \mathrm{ball}(y_0, r)$ or
$z_2 \in \mathrm{ball}(y_0, r)$ satisfies $z_1 = z_2$. -/
private lemma eq_of_mem_metricPairs_of_ball_subset [NormedSpace ℝ E] {A B : Set E}
    {y0 : E} {r : ℝ} (hA : Metric.ball y0 r ⊆ A) (hB : Metric.ball y0 r ⊆ B)
    {z1 z2 : E} (hp : (z1, z2) ∈ metricPairs A B)
    (hz : z1 ∈ Metric.ball y0 r ∨ z2 ∈ Metric.ball y0 r) :
    z1 = z2 := by
  have hproj_eq : ∀ {C : Set E} {u v : E},
      Metric.ball y0 r ⊆ C → u ∈ Metric.ball y0 r → u ∈ metricProj C v → v = u := by
    intro C u v hC hu hproj
    by_contra hne
    have hdist_pos : 0 < dist v u := dist_pos.mpr hne
    have heta : 0 < r - dist u y0 := sub_pos.mpr (Metric.mem_ball.mp hu)
    let theta := min (1 / 2 : ℝ) ((r - dist u y0) / (2 * dist v u))
    have htheta_pos : 0 < theta := lt_min (by norm_num) (by positivity)
    have htheta_lt_one : theta < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let w := u + theta • (v - u)
    have hw_dist_u : dist w u < r - dist u y0 := by
      have hw_eq : dist w u = theta * dist v u := by
        rw [dist_eq_norm, show w - u = theta • (v - u) by dsimp [w]; abel,
          norm_smul, Real.norm_of_nonneg htheta_pos.le, dist_eq_norm]
      rw [hw_eq]
      calc
        theta * dist v u ≤ ((r - dist u y0) / (2 * dist v u)) * dist v u :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
        _ = (r - dist u y0) / 2 := by field_simp [hdist_pos.ne']
        _ < r - dist u y0 := by linarith
    have hw_ball : w ∈ Metric.ball y0 r := by
      rw [Metric.mem_ball]
      calc
        dist w y0 ≤ dist w u + dist u y0 := dist_triangle _ _ _
        _ < r := by linarith
    have hw_dist_v : dist v w < dist v u := by
      have hw_eq : dist v w = (1 - theta) * dist v u := by
        rw [dist_eq_norm, show v - w = (1 - theta) • (v - u) by
            dsimp [w]; rw [sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm]
      rw [hw_eq]
      nlinarith
    have hmin : dist v u ≤ dist v w := by
      rw [(mem_metricProj_iff.mp hproj).2]
      exact Metric.infDist_le_dist_of_mem (hC hw_ball)
    linarith
  obtain ⟨-, -, hproj⟩ := mem_metricPairs_iff.mp hp
  rcases hz with hz1 | hz2
  · rcases hproj with h1 | h2
    · exact (hproj_eq hA hz1 h1).symm
    · have hinf0 : Metric.infDist z1 B = 0 := Metric.infDist_zero_of_mem (hB hz1)
      have hdist0 : dist z1 z2 = 0 := (mem_metricProj_iff.mp h2).2.trans hinf0
      exact dist_eq_zero.mp hdist0
  · rcases hproj with h1 | h2
    · have hinf0 : Metric.infDist z2 A = 0 := Metric.infDist_zero_of_mem (hA hz2)
      have hdist0 : dist z2 z1 = 0 := (mem_metricProj_iff.mp h1).2.trans hinf0
      exact (dist_eq_zero.mp hdist0).symm
    · exact hproj_eq hB hz2 h2

/-- Local constancy and continuity of any metric selection passing through an interior point of
$\mathrm{Graph}(F)$ (`lemma_contin`). -/
theorem lemma_contin [NormedSpace ℝ E] {F : ℝ → NonemptyCompacts E} {a b xstar : ℝ} {ystar : E}
    (hp : (xstar, ystar) ∈ interior (svfGraph F a b))
    {s : ℝ → E} (hs : IsMetricSelection F a b s) (hval : s xstar = ystar) :
    (∃ delta > 0, ∀ t ∈ Metric.ball xstar delta, s t = ystar) ∧ ContinuousAt s xstar := by
  rw [mem_interior_iff_mem_nhds, nhds_prod_eq, Filter.mem_prod_iff] at hp
  obtain ⟨U, hU, V, hV, hUV⟩ := hp
  obtain ⟨dx, hdx_pos, hdx⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨dy, hdy_pos, hdy⟩ := Metric.mem_nhds_iff.mp hV
  have hbox : ∀ t ∈ Metric.ball xstar dx, ∀ w ∈ Metric.ball ystar dy,
      t ∈ Icc a b ∧ w ∈ (F t : Set E) := fun t ht w hw ↦
    mem_svfGraph_iff.mp (hUV (mk_mem_prod (hdx ht) (hdy hw)))
  have hxab : xstar ∈ Icc a b := (hbox xstar (Metric.mem_ball_self hdx_pos)
    ystar (Metric.mem_ball_self hdy_pos)).1
  have hxb_lt : xstar < b := by
    by_contra hge
    have heq : xstar = b := le_antisymm hxab.2 (not_lt.mp hge)
    have hmem : xstar + dx / 2 ∈ Metric.ball xstar dx := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hle := (hbox _ hmem ystar (Metric.mem_ball_self hdy_pos)).1.2
    linarith
  obtain ⟨-, chi, phi, hchain, hmesh, hconv⟩ := isMetricSelection_iff.mp hs
  have hconst_ball : ∀ t ∈ Metric.ball xstar (dx / 2), s t = ystar := by
    intro t ht
    have htb_lt : t < b := by
      have hmem : t + dx / 2 ∈ Metric.ball xstar dx := by
        rw [Metric.mem_ball] at ht ⊢
        calc
          dist (t + dx / 2) xstar ≤ dist (t + dx / 2) t + dist t xstar := dist_triangle _ _ _
          _ < dx / 2 + dx / 2 := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
            exact add_lt_add_right ht _
          _ = dx := by ring
      have hle := (hbox _ hmem ystar (Metric.mem_ball_self hdy_pos)).1.2
      linarith
    have htab : t ∈ Icc a b := (hbox t (Metric.ball_subset_ball (by linarith) ht)
      ystar (Metric.mem_ball_self hdy_pos)).1
    have hev_mesh : ∀ᶠ k in atTop, mesh (chi k) < dx / 4 := by
      filter_upwards [eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hmesh (dx / 4) (by positivity))] with k hk
      have hmesh_nonneg : 0 ≤ mesh (chi k) :=
        le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hk
    have hev_xstar : ∀ᶠ k in atTop, chainFunc (chi k) (phi k) xstar ∈ Metric.ball ystar dy := by
      have hlim := hconv xstar hxab
      rw [hval] at hlim
      exact hlim (Metric.ball_mem_nhds ystar hdy_pos)
    have hev_eq : ∀ᶠ k in atTop, chainFunc (chi k) (phi k) t = chainFunc (chi k) (phi k) xstar := by
      filter_upwards [hev_mesh, hev_xstar] with k hk_mesh hk_ball
      obtain ⟨i0, hi0⟩ := exists_subinterval_of_mem_Ico (chi k) hxab.1 hxb_lt
      obtain ⟨i1, hi1⟩ := exists_subinterval_of_mem_Ico (chi k) htab.1 htb_lt
      rw [chainFunc_of_mem_Ico (chi k) (phi k) i0 hi0] at hk_ball
      rw [chainFunc_of_mem_Ico (chi k) (phi k) i1 hi1,
        chainFunc_of_mem_Ico (chi k) (phi k) i0 hi0]
      have hi0_ball : ∀ q ∈ Icc ((chi k).pts i0.castSucc) ((chi k).pts i0.succ),
          q ∈ Metric.ball xstar dx := by
        intro q hq
        have hstep : (chi k).pts i0.succ - (chi k).pts i0.castSucc ≤ mesh (chi k) :=
          Finset.le_sup'
            (fun m : Fin (chi k).n ↦ (chi k).pts m.succ - (chi k).pts m.castSucc)
            (Finset.mem_univ i0)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩ <;> linarith [hi0.1, hi0.2, hq.1, hq.2]
      have hi1_ball : ∀ q ∈ Icc ((chi k).pts i1.castSucc) ((chi k).pts i1.succ),
          q ∈ Metric.ball xstar dx := by
        intro q hq
        have hstep : (chi k).pts i1.succ - (chi k).pts i1.castSucc ≤ mesh (chi k) :=
          Finset.le_sup'
            (fun m : Fin (chi k).n ↦ (chi k).pts m.succ - (chi k).pts m.castSucc)
            (Finset.mem_univ i1)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht ⊢
        refine ⟨?_, ?_⟩ <;> linarith [hi1.1, hi1.2, hq.1, hq.2, ht.1, ht.2]
      have hnode_ball : ∀ m : Fin ((chi k).n + 1),
          min i0.1 i1.1 ≤ m.1 → m.1 ≤ max i0.1 i1.1 → (chi k).pts m ∈ Metric.ball xstar dx := by
        intro m hm_lo hm_hi
        have hlo_pt : min ((chi k).pts i0.castSucc) ((chi k).pts i1.castSucc) ≤ (chi k).pts m := by
          rcases le_total i0.1 i1.1 with h01 | h10
          · rw [min_eq_left ((chi k).strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr h01))]
            exact (chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
          · rw [min_eq_right ((chi k).strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr h10))]
            exact (chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have hhi_pt : (chi k).pts m ≤ max ((chi k).pts i0.succ) ((chi k).pts i1.succ) := by
          rcases le_total i0.1 i1.1 with h01 | h10
          · rw [max_eq_right ((chi k).strictMono.monotone (Fin.succ_le_succ_iff.mpr h01))]
            exact (chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
          · rw [max_eq_left ((chi k).strictMono.monotone (Fin.succ_le_succ_iff.mpr h10))]
            exact (chi k).strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have hlo_ball : min ((chi k).pts i0.castSucc) ((chi k).pts i1.castSucc) ∈
            Metric.ball xstar dx := by
          rcases min_cases ((chi k).pts i0.castSucc) ((chi k).pts i1.castSucc) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]
            exact hi0_ball _ ⟨le_rfl, (chi k).strictMono.monotone (Fin.castSucc_le_succ i0)⟩
          · rw [heq]
            exact hi1_ball _ ⟨le_rfl, (chi k).strictMono.monotone (Fin.castSucc_le_succ i1)⟩
        have hhi_ball : max ((chi k).pts i0.succ) ((chi k).pts i1.succ) ∈
            Metric.ball xstar dx := by
          rcases max_cases ((chi k).pts i0.succ) ((chi k).pts i1.succ) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]
            exact hi0_ball _ ⟨(chi k).strictMono.monotone (Fin.castSucc_le_succ i0), le_rfl⟩
          · rw [heq]
            exact hi1_ball _ ⟨(chi k).strictMono.monotone (Fin.castSucc_le_succ i1), le_rfl⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hlo_ball hhi_ball ⊢
        refine ⟨?_, ?_⟩ <;> linarith [hlo_ball.1, hhi_ball.2]
      have hstep_eq : ∀ q : Fin (chi k).n,
          min i0.1 i1.1 ≤ q.1 → q.1 + 1 ≤ max i0.1 i1.1 →
          (phi k q.castSucc ∈ Metric.ball ystar dy ∨ phi k q.succ ∈ Metric.ball ystar dy) →
          phi k q.castSucc = phi k q.succ := by
        intro q hq_lo hq_hi hor
        exact eq_of_mem_metricPairs_of_ball_subset
          (fun w hw ↦ (hbox _ (hnode_ball q.castSucc hq_lo (by dsimp; omega)) w hw).2)
          (fun w hw ↦ (hbox _ (hnode_ball q.succ (by dsimp; omega) hq_hi) w hw).2)
          ((isMetricChain_iff.mp (hchain k)).2 q) hor
      rcases le_total i0.1 i1.1 with h01 | h10
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h01
        suffices H : ∀ (r : ℕ) (hr : i0.1 + r ≤ i1.1),
            phi k ⟨i0.1 + r, by omega⟩ = phi k i0.castSucc by
          have hfin := H d (by omega)
          have hidx : (⟨i0.1 + d, by omega⟩ : Fin ((chi k).n + 1)) = i1.castSucc := by
            ext; dsimp; omega
          rwa [hidx] at hfin
        intro r
        induction r with
        | zero =>
            intro _
            rfl
        | succ r ih =>
            intro hr
            let q : Fin (chi k).n := ⟨i0.1 + r, by omega⟩
            have hprev : phi k q.castSucc = phi k i0.castSucc := ih (by omega)
            have hq_eq : phi k q.castSucc = phi k q.succ :=
              hstep_eq q (by dsimp [q]; omega) (by dsimp [q]; omega)
                (Or.inl (hprev ▸ hk_ball))
            exact hq_eq.symm.trans hprev
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h10
        suffices H : ∀ (r : ℕ) (hr : i1.1 + r ≤ i0.1),
            phi k ⟨i1.1 + r, by omega⟩ = phi k i0.castSucc by
          have hfin := H 0 (by omega)
          have hidx : (⟨i1.1 + 0, by omega⟩ : Fin ((chi k).n + 1)) = i1.castSucc := Fin.ext rfl
          rwa [hidx] at hfin
        intro r
        have hstep_bwd : ∀ (m : ℕ) (hm : m ≤ d),
            phi k ⟨i1.1 + (d - m), by omega⟩ = phi k i0.castSucc := by
          intro m
          induction m with
          | zero =>
              intro _
              have hidx : (⟨i1.1 + (d - 0), by omega⟩ : Fin ((chi k).n + 1)) = i0.castSucc := by
                ext; dsimp; omega
              rw [hidx]
          | succ m ihm =>
              intro hm
              let q : Fin (chi k).n := ⟨i1.1 + (d - (m + 1)), by omega⟩
              have hsucc_eq : q.succ = ⟨i1.1 + (d - m), by omega⟩ := by
                ext; dsimp [q]; omega
              have hnext : phi k q.succ = phi k i0.castSucc := hsucc_eq ▸ ihm (by omega)
              have hq_eq : phi k q.castSucc = phi k q.succ :=
                hstep_eq q (by dsimp [q]; omega) (by dsimp [q]; omega)
                  (Or.inr (hnext ▸ hk_ball))
              exact hq_eq.trans hnext
        intro hr
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i1.1 + r ≤ i1.1 + d by omega)
        have hrm : d - m = r := by omega
        have hfin := hstep_bwd m (by omega)
        have hidx : (⟨i1.1 + (d - m), by omega⟩ : Fin ((chi k).n + 1)) = ⟨i1.1 + r, by omega⟩ := by
          ext; dsimp; omega
        rwa [hidx] at hfin
    have hlim_t := (hconv t htab).congr' hev_eq
    have hlim_xstar := hconv xstar hxab
    rw [hval] at hlim_xstar
    exact tendsto_nhds_unique hlim_t hlim_xstar
  refine ⟨⟨dx / 2, by positivity, hconst_ball⟩, ?_⟩
  have hev_const : s =ᶠ[𝓝 xstar] fun _ ↦ ystar := by
    filter_upwards [Metric.ball_mem_nhds xstar (show 0 < dx / 2 by positivity)] with t ht
    exact hconst_ball t ht
  exact continuousAt_const.congr hev_const.symm

end InteriorGraph

end Papers.arxiv_2304_12375
