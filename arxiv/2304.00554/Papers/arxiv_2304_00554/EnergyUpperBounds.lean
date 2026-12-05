module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.SpectralPrelims
public import Papers.arxiv_2304_00554.ZagrebBounds

/-!
# Upper Bounds for the $A_\alpha$-Energy of Graphs

Formalizes Section 4 `theorem5` and its two corollaries from Konch–Bharali–Pirzada
(`arXiv:2304.00554`), including the exact repaired equality characterizations for edgeless graphs
and $1$-regular matchings $\frac{n}{2} K_2$.

## Main declarations

* `thm_5_convexAdjEnergy_le_sqrt_card_mul`, `thm_5_convexAdjEnergy_le`:
  general upper bound $E(A_\alpha(G)) \le \sqrt{\frac{y}{n}} +
  \sqrt{(n - 1)\left(y - \frac{y}{n}\right)} = \sqrt{n y}$.
* `thm_5_convexAdjEnergy_eq_iff`, `thm_5_convexAdjEnergy_eq_iff_pos_edges`:
  repaired equality characterization ($m = 0$ or $G$ is $1$-regular).
* `cor_thm_5_connected`, `cor_thm_5_connected_eq_iff`,
  `cor_thm_5_connected_eq_iff_iso_top_fin_two`, `cor_thm_5_connected_eq_iff_top_and_card`,
  `cor_thm_5_connected_eq_iff_card_one_or_two`:
  connected Fath–Tabar upper bound and $K_2$ equality characterization.
* `cor_thm_5_regular`, `cor_thm_5_regular_eq_iff`, `cor_thm_5_connected_regular`:
  regular graph upper bound $E(A_\alpha(G)) \le n (1 - \alpha) \sqrt{2m / n}$ and equality
  characterizations.

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* `\label{theorem5}` (`L429-473`): `thm_5_convexAdjEnergy_{le,eq_iff,eq_iff_pos_edges}` (repaired
  to include $m = 0$ and 1-regular matchings).
* Corollary 1 of `\label{theorem5}` (`L475-484`): `cor_thm_5_connected*`.
* Corollary 2 of `\label{theorem5}` (`L485-494`): `cor_thm_5_regular*`,
  `cor_thm_5_connected_regular` (repaired for disconnected regular $m = 0$ and $(n/2) K_2$).
-/

public section

open scoped Matrix Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Algebraic, Spectral, and Combinatorial Helpers -/

section Helpers

private lemma thm_5_rhs_eq_sqrt_card_mul {n y : ℝ} (hn : 1 ≤ n) (hy : 0 ≤ y) :
    Real.sqrt (y / n) + Real.sqrt ((n - 1) * (y - y / n)) = Real.sqrt (n * y) := by
  have hn0 : 0 < n := by linarith
  have ha : 0 ≤ y / n := div_nonneg hy hn0.le
  have hb_eq : (n - 1) * (y - y / n) = ((n - 1) ^ 2 / n) * y := by
    field_simp
  have hb : 0 ≤ (n - 1) * (y - y / n) := by
    rw [hb_eq]
    positivity
  have hab : (y / n) * ((n - 1) * (y - y / n)) = ((n - 1) * y / n) ^ 2 := by
    field_simp
  have hsqrt_ab : Real.sqrt ((y / n) * ((n - 1) * (y - y / n))) = (n - 1) * y / n := by
    rw [hab, Real.sqrt_sq (by positivity)]
  have hsq : (Real.sqrt (y / n) + Real.sqrt ((n - 1) * (y - y / n))) ^ 2 = n * y := by
    calc (Real.sqrt (y / n) + Real.sqrt ((n - 1) * (y - y / n))) ^ 2
        = Real.sqrt (y / n) ^ 2 + Real.sqrt ((n - 1) * (y - y / n)) ^ 2 +
            2 * (Real.sqrt (y / n) * Real.sqrt ((n - 1) * (y - y / n))) := by ring
      _ = y / n + (n - 1) * (y - y / n) +
            2 * Real.sqrt ((y / n) * ((n - 1) * (y - y / n))) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb, ← Real.sqrt_mul ha]
      _ = y / n + (n - 1) * (y - y / n) + 2 * ((n - 1) * y / n) := by rw [hsqrt_ab]
      _ = n * y := by field_simp; ring
  rw [← hsq, Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

private lemma sum_sq_abs_deviation_sub_mean {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V),
        (|convexAdjDeviation G α i| - convexAdjEnergy G α / (Fintype.card V : ℝ)) ^ 2 =
      convexAdjEnergyVar G α - convexAdjEnergy G α ^ 2 / (Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  let μ : ℝ := convexAdjEnergy G α / n
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : Fin (Fintype.card V),
      (|convexAdjDeviation G α i| - μ) ^ 2 =
        convexAdjDeviation G α i ^ 2 - 2 * μ * |convexAdjDeviation G α i| + μ ^ 2 := fun i ↦ by
    rw [sub_sq, sq_abs]
    ring
  have hE : ∑ i : Fin (Fintype.card V), |convexAdjDeviation G α i| = convexAdjEnergy G α :=
    (convexAdjEnergy_def G α).symm
  change ∑ i : Fin (Fintype.card V), (|convexAdjDeviation G α i| - μ) ^ 2 = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    lemma_2_sum_sq_deviation]
  rw [hE]
  dsimp only [μ, n]
  field_simp
  ring

private lemma isHermitian_sub_smul_sq_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (μ h : ℝ) :
    (A - μ • (1 : Matrix V V ℝ)) ^ 2 = h ^ 2 • (1 : Matrix V V ℝ) ↔
      ∀ i : Fin (Fintype.card V), (hA.eigenvalues₀ i - μ) ^ 2 = h ^ 2 := by
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
  have hdiag : Matrix.diagonal hA.eigenvalues - μ • (1 : Matrix V V ℝ) =
      Matrix.diagonal (fun j ↦ hA.eigenvalues j - μ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hspec : A = Φ (Matrix.diagonal hA.eigenvalues) := by
    simpa [Φ] using hA.spectral_theorem
  have hsub :
      A - μ • (1 : Matrix V V ℝ) = Φ (Matrix.diagonal (fun j ↦ hA.eigenvalues j - μ)) := by
    rw [← hdiag, map_sub, map_smul, map_one, ← hspec]
  have hdiag_sq : (Matrix.diagonal fun j ↦ hA.eigenvalues j - μ) ^ 2 =
      Matrix.diagonal (fun j ↦ (hA.eigenvalues j - μ) ^ 2) := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    exact (sq _).symm
  have hsq : (A - μ • (1 : Matrix V V ℝ)) ^ 2 =
      Φ (Matrix.diagonal (fun j ↦ (hA.eigenvalues j - μ) ^ 2)) := by
    rw [hsub, ← map_pow, hdiag_sq]
  have hrhs : h ^ 2 • (1 : Matrix V V ℝ) = Φ (Matrix.diagonal (fun _ : V ↦ h ^ 2)) := by
    have hconst : h ^ 2 • (1 : Matrix V V ℝ) = Matrix.diagonal (fun _ : V ↦ h ^ 2) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [← map_one Φ, ← map_smul Φ (h ^ 2) (1 : Matrix V V ℝ), hconst]
  have hinj : Function.Injective Φ := Φ.injective
  rw [hsq, hrhs, hinj.eq_iff]
  have hdiag_iff : Matrix.diagonal (fun j ↦ (hA.eigenvalues j - μ) ^ 2) =
      Matrix.diagonal (fun _ : V ↦ h ^ 2) ↔ ∀ j : V, (hA.eigenvalues j - μ) ^ 2 = h ^ 2 := by
    refine ⟨fun heq j ↦ ?_, fun heq ↦ congrArg Matrix.diagonal (funext heq)⟩
    simpa using congrFun (congrArg Matrix.diag heq) j
  rw [hdiag_iff]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun heq i ↦ ?_, fun heq j ↦ heq (e.symm j)⟩
  simpa [Matrix.IsHermitian.eigenvalues, e] using heq (e i)

private lemma convexAdjMatrix_sub_smul_sq_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) (u : V) :
    ((G.convexAdjMatrix α - μ • (1 : Matrix V V ℝ)) ^ 2) u u =
      (α * (G.degree u : ℝ) - μ) ^ 2 + (1 - α) ^ 2 * (G.degree u : ℝ) := by
  let B := G.convexAdjMatrix α - μ • (1 : Matrix V V ℝ)
  change (B ^ 2) u u = _
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hdiag : B u u * B u u = (α * (G.degree u : ℝ) - μ) ^ 2 := by
    simp [B, sq]
  have hoff : ∑ w ∈ Finset.univ.erase u, B u w * B w u =
      ∑ w ∈ Finset.univ.erase u, (if G.Adj u w then (1 - α) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    by_cases hadj : G.Adj u w
    · simp [B, hwu, hwu.symm, G.adj_comm, hadj, sq]
    · simp [B, hwu, hwu.symm, G.adj_comm, hadj]
  have hsum : ∑ w ∈ Finset.univ.erase u, (if G.Adj u w then (1 - α) ^ 2 else 0) =
      (1 - α) ^ 2 * (G.degree u : ℝ) := by
    have hfull : ∑ w : V, (if G.Adj u w then (1 - α) ^ 2 else 0) =
        ∑ w ∈ Finset.univ.erase u, (if G.Adj u w then (1 - α) ^ 2 else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp
    have hsub : Finset.univ.filter (fun w : V ↦ G.Adj u w) = G.neighborFinset u := by
      ext w
      simp [mem_neighborFinset]
    rw [← hfull, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  rw [hdiag, hoff, hsum]

private lemma convexAdjMatrix_sub_smul_sq_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) {u v : V} (huv : u ≠ v) :
    ((G.convexAdjMatrix α - μ • (1 : Matrix V V ℝ)) ^ 2) u v =
      (if G.Adj u v then (1 - α) * (α * (G.degree u : ℝ) + α * (G.degree v : ℝ) - 2 * μ) else 0) +
        (1 - α) ^ 2 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
  let B := G.convexAdjMatrix α - μ • (1 : Matrix V V ℝ)
  change (B ^ 2) u v = _
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
  have hhead : B u u * B u v + B u v * B v v =
      if G.Adj u v then
        (1 - α) * (α * (G.degree u : ℝ) + α * (G.degree v : ℝ) - 2 * μ)
      else 0 := by
    by_cases hadj : G.Adj u v
    · simp [B, huv, hadj]
      ring
    · simp [B, huv, hadj]
  have htail : ∑ w ∈ (Finset.univ.erase u).erase v, B u w * B w v =
      (1 - α) ^ 2 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
    have hterm : ∑ w ∈ (Finset.univ.erase u).erase v, B u w * B w v =
        ∑ w ∈ (Finset.univ.erase u).erase v,
          (if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 - α) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne hwu.symm, Matrix.one_apply_ne hwv, mul_zero, sub_zero,
        G.convexAdjMatrix_apply_ne α hwu.symm, G.convexAdjMatrix_apply_ne α hwv,
        Finset.mem_inter, G.mem_neighborFinset, G.adj_comm v w]
      by_cases huw : G.Adj u w <;> by_cases hwv' : G.Adj w v <;> simp [huw, hwv', sq]
    have hu_nmem : u ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h ↦
      G.notMem_neighborFinset_self u (Finset.mem_inter.mp h).1
    have hv_nmem : v ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h ↦
      G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).2
    have h1 : ∑ w ∈ Finset.univ.erase u,
          (if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 - α) ^ 2 else 0) =
        ∑ w ∈ (Finset.univ.erase u).erase v,
          (if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 - α) ^ 2 else 0) := by
      rw [← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem, ite_eq_right_iff.mpr (fun h ↦
        absurd h hv_nmem), zero_add]
    have h2 : ∑ w : V,
          (if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 - α) ^ 2 else 0) =
        ∑ w ∈ Finset.univ.erase u,
          (if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 - α) ^ 2 else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), ite_eq_right_iff.mpr (fun h ↦
        absurd h hu_nmem), zero_add]
    rw [hterm, ← h1, ← h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  linarith

private lemma isRegularOfDegree_one_of_sq_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α h : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hmat : (G.convexAdjMatrix α - convexAdjMean G α • (1 : Matrix V V ℝ)) ^ 2 =
      h ^ 2 • (1 : Matrix V V ℝ)) :
    G.IsRegularOfDegree 1 := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
  have hcommon_empty : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
    intro u v huv hnadj
    have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u v) hmat
    rw [convexAdjMatrix_sub_smul_sq_offDiag G α (convexAdjMean G α) huv,
      ite_eq_right_iff.mpr (fun hadj ↦ absurd hadj hnadj), zero_add,
      Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero] at hentry
    have hcard0 : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) = 0 :=
      (mul_eq_zero.mp hentry).resolve_left (sq_pos_of_pos h1α_pos).ne'
    exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard0)
  have htwins_of_adj : ∀ {u v : V}, G.Adj u v → G.AreTrueTwins u v := by
    intro u v huv
    refine ⟨huv, fun w hwu hwv ↦ ?_⟩
    constructor
    · intro huw
      by_contra hnvw
      have hu_mem : u ∈ G.neighborFinset v ∩ G.neighborFinset w := by
        simp [G.mem_neighborFinset, huv.symm, huw.symm]
      rw [hcommon_empty v w hwv.symm hnvw] at hu_mem
      exact Finset.notMem_empty u hu_mem
    · intro hvw
      by_contra hnuw
      have hv_mem : v ∈ G.neighborFinset u ∩ G.neighborFinset w := by
        simp [G.mem_neighborFinset, huv, hvw.symm]
      rw [hcommon_empty u w hwu.symm hnuw] at hv_mem
      exact Finset.notMem_empty v hv_mem
  have hdeg_adj : ∀ {u v : V}, G.Adj u v →
      (1 + α) * (G.degree u : ℝ) = 2 * convexAdjMean G α + (1 - α) := by
    intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    have htw := htwins_of_adj huv
    have hduv : G.degree u = G.degree v := htw.degree_eq
    have hinter : G.neighborFinset u ∩ G.neighborFinset v = (G.neighborFinset u).erase v := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]
      refine ⟨fun ⟨huw, hvw⟩ ↦ ⟨G.ne_of_adj hvw.symm, huw⟩, fun ⟨hwv, huw⟩ ↦ ⟨huw, ?_⟩⟩
      exact (htw.adj_iff (G.ne_of_adj huw).symm hwv).mp huw
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have h1du : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    have hcard_inter :
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) = (G.degree u : ℝ) - 1 := by
      rw [hinter, Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree,
        Nat.cast_sub h1du, Nat.cast_one]
    have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u v) hmat
    rw [convexAdjMatrix_sub_smul_sq_offDiag G α (convexAdjMean G α) hne,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd huv hnot), hcard_inter, hduv,
      Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at hentry
    have hfac :
        (1 - α) * ((1 + α) * (G.degree v : ℝ) - (2 * convexAdjMean G α + (1 - α))) = 0 := by
      linear_combination hentry
    rw [hduv]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1α_ne)
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  have hex : ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, G.mem_edgeFinset.mp he⟩
  obtain ⟨u₀, v₀, huv₀⟩ := hex
  let d₀ : ℕ := G.degree u₀
  have hd₀_pos : 1 ≤ d₀ := by
    dsimp only [d₀]
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u₀ v₀).mpr huv₀⟩
  have hd₀_eq : (1 + α) * (d₀ : ℝ) = 2 * convexAdjMean G α + (1 - α) := hdeg_adj huv₀
  have h1pα_pos : 0 < 1 + α := by linarith
  have hall_deg : ∀ u : V, G.degree u = 0 ∨ G.degree u = d₀ := fun u ↦ by
    rcases Nat.eq_zero_or_pos (G.degree u) with hu0 | hu_pos
    · exact Or.inl hu0
    · right
      rw [← G.card_neighborFinset_eq_degree] at hu_pos
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hu_pos
      have hu_eq := hdeg_adj ((G.mem_neighborFinset u w).mp hw)
      have hcast : (G.degree u : ℝ) = (d₀ : ℝ) :=
        mul_left_cancel₀ h1pα_pos.ne' (hu_eq.trans hd₀_eq.symm)
      exact Nat.cast_injective hcast
  let S : Finset V := Finset.univ.filter fun u : V ↦ G.degree u = d₀
  let R : Finset V := Finset.univ.filter fun u : V ↦ G.degree u = 0
  have hdisj : Disjoint S R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : S ∪ R = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, R]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (hall_deg u).symm⟩
  have hcard_sr : S.card + R.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hs_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have h2m : 2 * (#G.edgeFinset : ℝ) = (S.card : ℝ) * (d₀ : ℝ) := by
    have hsum : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← hsum, ← hunion, Finset.sum_union hdisj]
    have hS : ∑ u ∈ S, (G.degree u : ℝ) = (S.card : ℝ) * (d₀ : ℝ) := by
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
        Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ u ∈ R, (G.degree u : ℝ) = 0 := by
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]]
      simp
    rw [hS, hR, add_zero]
  have hpbar : 2 * convexAdjMean G α * ((S.card : ℝ) + (R.card : ℝ)) =
      2 * α * (S.card : ℝ) * (d₀ : ℝ) := by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_real : (Fintype.card V : ℝ) = (S.card : ℝ) + (R.card : ℝ) := by
      exact_mod_cast hcard_sr.symm
    rw [convexAdjMean_def, ← hcard_real]
    calc 2 * (2 * α * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)
        = 2 * α * (2 * (#G.edgeFinset : ℝ)) := by field_simp
      _ = 2 * α * ((S.card : ℝ) * (d₀ : ℝ)) := by rw [h2m]
      _ = 2 * α * (S.card : ℝ) * (d₀ : ℝ) := by ring
  by_cases hr0 : R.card = 0
  · have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr0, Nat.cast_zero, add_zero] at hpbar
    have hmean : 2 * convexAdjMean G α = 2 * α * (d₀ : ℝ) := by
      have hsub : (2 * convexAdjMean G α - 2 * α * (d₀ : ℝ)) * (S.card : ℝ) = 0 := by
        linear_combination hpbar
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hs_ne)
    have hd1_real : (1 - α) * ((d₀ : ℝ) - 1) = 0 := by linarith
    have hd1_cast : (d₀ : ℝ) = ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd1_real).resolve_left h1α_ne)
    have hd1 : d₀ = 1 := Nat.cast_injective hd1_cast
    intro u
    have hRe : R = ∅ := Finset.card_eq_zero.mp hr0
    rcases hall_deg u with hu0 | hud
    · have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
      rw [hRe] at huR
      exact absurd huR (Finset.notMem_empty u)
    · rw [hud, hd1]
  · obtain ⟨w, hwR⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr0)
    have hw0 : G.degree w = 0 := (Finset.mem_filter.mp hwR).2
    have hdiag_w := congrArg (fun M : Matrix V V ℝ ↦ M w w) hmat
    rw [convexAdjMatrix_sub_smul_sq_diag, hw0, Nat.cast_zero, mul_zero, zero_sub, neg_sq,
      mul_zero, add_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag_w
    have hdiag_u := congrArg (fun M : Matrix V V ℝ ↦ M u₀ u₀) hmat
    rw [convexAdjMatrix_sub_smul_sq_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hdiag_u
    change (α * (d₀ : ℝ) - convexAdjMean G α) ^ 2 + (1 - α) ^ 2 * (d₀ : ℝ) = h ^ 2 at hdiag_u
    have hd₀_ne : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (d₀ : ℝ) * (α ^ 2 * (d₀ : ℝ) - 2 * α * convexAdjMean G α + (1 - α) ^ 2) = 0 := by
      linear_combination hdiag_u - hdiag_w
    have hquad : α ^ 2 * (d₀ : ℝ) - 2 * α * convexAdjMean G α + (1 - α) ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hd₀_ne
    have hα_prod : α * ((d₀ : ℝ) + 1) = 1 := by linear_combination -hquad + α * hd₀_eq
    have hpbar_eq : 2 * convexAdjMean G α = (d₀ : ℝ) := by linarith
    have hcontr : ((d₀ : ℝ) + 1) * ((S.card : ℝ) + (R.card : ℝ)) * (d₀ : ℝ) =
        2 * (S.card : ℝ) * (d₀ : ℝ) := by
      calc ((d₀ : ℝ) + 1) * ((S.card : ℝ) + (R.card : ℝ)) * (d₀ : ℝ)
          = ((d₀ : ℝ) + 1) * (2 * convexAdjMean G α * ((S.card : ℝ) + (R.card : ℝ))) := by
            rw [hpbar_eq]; ring
        _ = ((d₀ : ℝ) + 1) * (2 * α * (S.card : ℝ) * (d₀ : ℝ)) := by rw [hpbar]
        _ = 2 * (α * ((d₀ : ℝ) + 1)) * (S.card : ℝ) * (d₀ : ℝ) := by ring
        _ = 2 * (S.card : ℝ) * (d₀ : ℝ) := by rw [hα_prod]; ring
    have hcontr2 : ((d₀ : ℝ) + 1) * ((S.card : ℝ) + (R.card : ℝ)) = 2 * (S.card : ℝ) := by
      have hsub :
          (((d₀ : ℝ) + 1) * ((S.card : ℝ) + (R.card : ℝ)) - 2 * (S.card : ℝ)) * (d₀ : ℝ) = 0 := by
        linear_combination hcontr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hd₀_ne)
    have hd₀R : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr hd₀_pos
    have hsR : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hs_pos
    have hrR : (1 : ℝ) ≤ (R.card : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr0)
    nlinarith

private lemma isRegularOfDegree_one_adjMatrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ) ^ 2 = 1 := by
  ext u v
  rw [sq, Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    rw [Matrix.one_apply_eq]
    have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u =
        if G.Adj u w then (1 : ℝ) else 0 := fun w ↦ by
      simp [adjMatrix_apply, G.adj_comm]
    have hsub : Finset.univ.filter (fun w : V ↦ G.Adj u w) = G.neighborFinset u := by
      ext w
      simp [mem_neighborFinset]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
      G.card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul, mul_one, Nat.cast_one]
  · rw [Matrix.one_apply_ne huv]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases huw : G.Adj u w <;> by_cases hwv : G.Adj w v
    · have hpair : ({u, v} : Finset V) ⊆ G.neighborFinset w := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact huw.symm
        · exact hwv
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair huv, G.card_neighborFinset_eq_degree, hreg w] at h2
      omega
    · simp [adjMatrix_apply, huw, hwv]
    · simp [adjMatrix_apply, huw, hwv]
    · simp [adjMatrix_apply, huw, hwv]

private lemma convexAdjEnergy_eq_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1)
    (α : ℝ) :
    convexAdjEnergy G α = Real.sqrt ((Fintype.card V : ℝ) * convexAdjEnergyVar G α) := by
  have hmean : convexAdjMean G α = α := by
    rw [isRegularOfDegree_convexAdjMean_eq hreg, Nat.cast_one, mul_one]
  have hdeg : G.degMatrix ℝ = (1 : Matrix V V ℝ) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [degMatrix, hreg u]
    · simp [degMatrix, huv]
  have hsub : G.convexAdjMatrix α - convexAdjMean G α • (1 : Matrix V V ℝ) =
      (1 - α) • G.adjMatrix ℝ := by
    rw [hmean, convexAdjMatrix_def, hdeg]
    abel
  have hmat : (G.convexAdjMatrix α - convexAdjMean G α • (1 : Matrix V V ℝ)) ^ 2 =
      (1 - α) ^ 2 • (1 : Matrix V V ℝ) := by
    rw [hsub, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq,
      isRegularOfDegree_one_adjMatrix_sq G hreg]
  have heigs := (isHermitian_sub_smul_sq_eq_iff (G.isHermitian_convexAdjMatrix α)
    (convexAdjMean G α) (1 - α)).mp hmat
  have habs : ∀ i : Fin (Fintype.card V), |convexAdjDeviation G α i| = |1 - α| := fun i ↦ by
    rw [← sq_eq_sq_iff_abs_eq_abs]
    simpa [convexAdjDeviation_def, sortedConvexAdjEigenvalue_def] using heigs i
  have hE : convexAdjEnergy G α = (Fintype.card V : ℝ) * |1 - α| := by
    rw [convexAdjEnergy_def, Finset.sum_congr rfl fun i _ ↦ habs i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hy : convexAdjEnergyVar G α = (Fintype.card V : ℝ) * (1 - α) ^ 2 := by
    rw [← lemma_2_sum_sq_deviation]
    have hsq : ∀ i : Fin (Fintype.card V), convexAdjDeviation G α i ^ 2 = (1 - α) ^ 2 :=
      fun i ↦ by
        simpa [convexAdjDeviation_def, sortedConvexAdjEigenvalue_def] using heigs i
    rw [Finset.sum_congr rfl fun i _ ↦ hsq i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hE, hy, show (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (1 - α) ^ 2) =
      ((Fintype.card V : ℝ) * |1 - α|) ^ 2 by rw [mul_pow, sq_abs]; ring,
    Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]

private lemma card_edgeFinset_eq_zero_iff_eq_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #G.edgeFinset = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext u v
  refine ⟨fun huv ↦ ?_, fun hbot ↦ by simp at hbot⟩
  have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  rw [Finset.card_eq_zero.mp h] at hmem
  exact absurd hmem (Finset.notMem_empty _)

private lemma connected_pos_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ #G.edgeFinset := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact Finset.card_pos.mpr ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩

private lemma connected_eq_top_of_card_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : Fintype.card V = 2) :
    G = ⊤ := by
  ext u v
  refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩
  have huv' : u ≠ v := huv
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv'
  | @cons _ w _ huw _ =>
    have hwu : w ≠ u := (G.ne_of_adj huw).symm
    have hwv : w = v := by
      by_contra hne
      classical
      have hcard3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv', hwu.symm]),
          Finset.card_pair (Ne.symm hne)]
      have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    rwa [← hwv]

private lemma connected_isRegularOfDegree_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.IsRegularOfDegree 1 ↔ Fintype.card V = 2 := by
  constructor
  · intro hreg
    obtain ⟨u₀⟩ := hG.nonempty
    have h1 : (G.neighborFinset u₀).card = 1 :=
      (G.card_neighborFinset_eq_degree u₀).trans (hreg u₀)
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
    have hadj0 : G.Adj u₀ v₀ :=
      (G.mem_neighborFinset u₀ v₀).mp (hv₀ ▸ Finset.mem_singleton_self v₀)
    have hne0 : u₀ ≠ v₀ := G.ne_of_adj hadj0
    have h2 : (G.neighborFinset v₀).card = 1 :=
      (G.card_neighborFinset_eq_degree v₀).trans (hreg v₀)
    obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp h2
    have hu₀_mem : u₀ ∈ ({w₀} : Finset V) :=
      hw₀ ▸ (G.mem_neighborFinset v₀ u₀).mpr hadj0.symm
    rw [Finset.mem_singleton] at hu₀_mem
    rw [← hu₀_mem] at hw₀
    classical
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({u₀, v₀} : Finset V) →
        b ∈ ({u₀, v₀} : Finset V) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        refine ih ?_
        have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
        rcases Finset.mem_insert.mp hx with rfl | hxv
        · rw [hv₀, Finset.mem_singleton] at hyN
          rw [hyN]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)
        · rw [Finset.mem_singleton.mp hxv, hw₀, Finset.mem_singleton] at hyN
          rw [hyN]
          exact Finset.mem_insert_self u₀ {v₀}
    have huniv : ({u₀, v₀} : Finset V) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun w ↦ ?_
      obtain ⟨p⟩ := hG u₀ w
      exact hwalk p (Finset.mem_insert_self u₀ {v₀})
    rw [← Finset.card_univ, ← huniv, Finset.card_pair hne0]
  · intro h2
    have htop := connected_eq_top_of_card_eq_two hG h2
    classical
    intro u
    have hnf : G.neighborFinset u = (⊤ : SimpleGraph V).neighborFinset u := by
      ext w
      simp [htop, ne_comm]
    rw [← G.card_neighborFinset_eq_degree, hnf, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.complete_graph_degree, h2]

end Helpers

/-! ### 2. Theorem 5 (`theorem5`) -/

section Theorem5

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cauchy–Schwarz upper bound for the $A_\alpha$-energy: for any nonempty graph and any
$\alpha \in \mathbb{R}$, $E(A_\alpha(G)) \le \sqrt{n y}$. -/
theorem thm_5_convexAdjEnergy_le_sqrt_card_mul [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α ≤ Real.sqrt ((Fintype.card V : ℝ) * convexAdjEnergyVar G α) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : 0 ≤ convexAdjEnergyVar G α - convexAdjEnergy G α ^ 2 / (Fintype.card V : ℝ) := by
    rw [← sum_sq_abs_deviation_sub_mean G α]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_le : convexAdjEnergy G α ^ 2 ≤ (Fintype.card V : ℝ) * convexAdjEnergyVar G α := by
    have hdiv : convexAdjEnergy G α ^ 2 / (Fintype.card V : ℝ) ≤ convexAdjEnergyVar G α := by
      linarith
    calc convexAdjEnergy G α ^ 2
        = (Fintype.card V : ℝ) * (convexAdjEnergy G α ^ 2 / (Fintype.card V : ℝ)) := by
          field_simp
      _ ≤ (Fintype.card V : ℝ) * convexAdjEnergyVar G α :=
          mul_le_mul_of_nonneg_left hdiv hn_pos.le
  rw [← Real.sqrt_sq (convexAdjEnergy_nonneg G α)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Split Cauchy–Schwarz upper bound for the $A_\alpha$-energy: for any nonempty graph and any
$\alpha \in \mathbb{R}$,
$E(A_\alpha(G)) \le \sqrt{\frac{y}{n}} + \sqrt{(n - 1)\left(y - \frac{y}{n}\right)}$. -/
theorem thm_5_convexAdjEnergy_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    convexAdjEnergy G α ≤
      Real.sqrt (convexAdjEnergyVar G α / (Fintype.card V : ℝ)) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (convexAdjEnergyVar G α - convexAdjEnergyVar G α / (Fintype.card V : ℝ))) := by
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [thm_5_rhs_eq_sqrt_card_mul hn (convexAdjEnergyVar_nonneg G α)]
  exact thm_5_convexAdjEnergy_le_sqrt_card_mul G α

/-- Equality characterization for `thm_5_convexAdjEnergy_le`: for $\alpha \in [0, 1)$, equality
holds iff $G$ has no edges (`#G.edgeFinset = 0`) or is $1$-regular
(`G.IsRegularOfDegree 1`). -/
theorem thm_5_convexAdjEnergy_eq_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        Real.sqrt (convexAdjEnergyVar G α / (Fintype.card V : ℝ)) +
          Real.sqrt (((Fintype.card V : ℝ) - 1) *
            (convexAdjEnergyVar G α - convexAdjEnergyVar G α / (Fintype.card V : ℝ))) ↔
      #G.edgeFinset = 0 ∨ G.IsRegularOfDegree 1 := by
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [thm_5_rhs_eq_sqrt_card_mul hn (convexAdjEnergyVar_nonneg G α)]
  constructor
  · intro heq
    by_cases hm : #G.edgeFinset = 0
    · exact Or.inl hm
    · right
      have hm_pos : 1 ≤ #G.edgeFinset := Nat.pos_of_ne_zero hm
      have hy_pos : 0 < convexAdjEnergyVar G α := convexAdjEnergyVar_pos G hm_pos hα1
      let h : ℝ := Real.sqrt (convexAdjEnergyVar G α / (Fintype.card V : ℝ))
      have hsq_eq : convexAdjEnergy G α ^ 2 = (Fintype.card V : ℝ) * convexAdjEnergyVar G α := by
        rw [heq, Real.sq_sqrt (mul_nonneg hn_pos.le hy_pos.le)]
      have hvar_zero :
          convexAdjEnergyVar G α - convexAdjEnergy G α ^ 2 / (Fintype.card V : ℝ) = 0 := by
        rw [hsq_eq]
        field_simp
        ring
      have hsum_zero : ∑ i : Fin (Fintype.card V),
          (|convexAdjDeviation G α i| - convexAdjEnergy G α / (Fintype.card V : ℝ)) ^ 2 = 0 := by
        rw [sum_sq_abs_deviation_sub_mean, hvar_zero]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum_zero
      have hmean_eq : convexAdjEnergy G α / (Fintype.card V : ℝ) = h := by
        dsimp only [h]
        rw [← Real.sqrt_sq (div_nonneg (convexAdjEnergy_nonneg G α) hn_pos.le), div_pow, hsq_eq]
        congr 1
        field_simp
      have habs_const : ∀ i : Fin (Fintype.card V), |convexAdjDeviation G α i| = h := fun i ↦ by
        have hi := sq_eq_zero_iff.mp (hsum_zero i (Finset.mem_univ i))
        rw [← hmean_eq]
        exact sub_eq_zero.mp hi
      have hdev_sq : ∀ i : Fin (Fintype.card V),
          (G.sortedConvexAdjEigenvalue α i - convexAdjMean G α) ^ 2 = h ^ 2 := fun i ↦ by
        rw [← convexAdjDeviation_def, ← sq_abs, habs_const i]
      have hmat := (isHermitian_sub_smul_sq_eq_iff (G.isHermitian_convexAdjMatrix α)
        (convexAdjMean G α) h).mpr (by simpa [sortedConvexAdjEigenvalue_def] using hdev_sq)
      exact isRegularOfDegree_one_of_sq_eq G hm_pos hα0 hα1 hmat
  · rintro (hm0 | hreg)
    · have hm_nat : #G.edgeFinset = 0 := hm0
      have hm_real : (#G.edgeFinset : ℝ) = 0 := by exact_mod_cast hm_nat
      have hdeg0 : ∀ v : V, G.degree v = 0 := by
        have hsum : ∑ v : V, G.degree v = 0 := by
          rw [G.sum_degrees_eq_twice_card_edges, hm_nat, mul_zero]
        exact fun v ↦ (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
      have hz0 : G.firstZagrebIndex = 0 := by
        rw [G.firstZagrebIndex_eq_sum_degree_sq]
        simp [hdeg0]
      have hy0 : convexAdjEnergyVar G α = 0 := by
        rw [convexAdjEnergyVar_def, hz0, hm_real]
        ring
      have hbot : G = ⊥ := (card_edgeFinset_eq_zero_iff_eq_bot G).mp hm_nat
      subst hbot
      have hE0 : convexAdjEnergy (⊥ : SimpleGraph V) α = 0 := by
        convert convexAdjEnergy_bot (V := V) α
      rw [hE0, hy0, mul_zero, Real.sqrt_zero]
    · exact convexAdjEnergy_eq_of_isRegularOfDegree_one G hreg α

/-- Equality characterization for `thm_5_convexAdjEnergy_le` on graphs with at least one edge
($1 \le m$): for $\alpha \in [0, 1)$, equality holds iff `G.IsRegularOfDegree 1`
($G \cong \frac{n}{2} K_2$). -/
theorem thm_5_convexAdjEnergy_eq_iff_pos_edges [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        Real.sqrt (convexAdjEnergyVar G α / (Fintype.card V : ℝ)) +
          Real.sqrt (((Fintype.card V : ℝ) - 1) *
            (convexAdjEnergyVar G α - convexAdjEnergyVar G α / (Fintype.card V : ℝ))) ↔
      G.IsRegularOfDegree 1 := by
  rw [thm_5_convexAdjEnergy_eq_iff G hα0 hα1]
  exact or_iff_right (by omega)

end Theorem5

/-! ### 3. Corollaries of Theorem 5 (`main.tex:475-494`) -/

section Corollaries

private lemma connected_var_le_fath_tabar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (α : ℝ) :
    (Fintype.card V : ℝ) * convexAdjEnergyVar G α ≤
      (Fintype.card V : ℝ) ^ 2 *
        (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
          α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hft := mul_le_mul_of_nonneg_left (lemma_8_fath_tabar_ineq G) (sq_nonneg α)
  have hy : convexAdjEnergyVar G α ≤
      2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 +
        (Fintype.card V : ℝ) * (α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
    rw [convexAdjEnergyVar_def]
    calc α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) -
          4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ)
        ≤ α ^ 2 * (4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
              (Fintype.card V : ℝ) / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) +
            (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) -
            4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) := by linarith
      _ = 2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 +
            (Fintype.card V : ℝ) * (α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
          ring
  have hmul := mul_le_mul_of_nonneg_left hy hn_pos.le
  have hrew : (Fintype.card V : ℝ) * (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 +
        (Fintype.card V : ℝ) * (α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2)) =
      (Fintype.card V : ℝ) ^ 2 *
        (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
          α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  linarith

private lemma isRegular_sqrt_card_mul_var {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) {α : ℝ} (hα : α ≤ 1) :
    Real.sqrt ((Fintype.card V : ℝ) * convexAdjEnergyVar G α) =
      (Fintype.card V : ℝ) * (1 - α) *
        Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hy : (Fintype.card V : ℝ) * convexAdjEnergyVar G α =
      ((Fintype.card V : ℝ) * (1 - α)) ^ 2 *
        (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) := by
    rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hreg.degreeVariance_eq_zero]
    field_simp
    ring
  rw [hy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hn_pos.le h1α)]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected Fath–Tabar upper bound on the $A_\alpha$-energy: for any connected graph `G` and
any $\alpha \in \mathbb{R}$,
$E(A_\alpha(G)) \le n \sqrt{\frac{2m(1 - \alpha)^2}{n} + \frac{\alpha^2}{4}(\Delta - \delta)^2}$.
-/
theorem cor_thm_5_connected {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (α : ℝ) :
    convexAdjEnergy G α ≤
      (Fintype.card V : ℝ) *
        Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
          α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
  have : Nonempty V := hG.nonempty
  have hle := thm_5_convexAdjEnergy_le_sqrt_card_mul G α
  have hft := Real.sqrt_le_sqrt (connected_var_le_fath_tabar hG α)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at hft
  exact hle.trans hft

/-- Equality characterization for `cor_thm_5_connected`: for a connected graph `G` with $2 \le n$
and $\alpha \in [0, 1)$, equality holds iff `Fintype.card V = 2` ($G \cong K_2$). -/
theorem cor_thm_5_connected_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) ↔
      Fintype.card V = 2 := by
  have : Nonempty V := hG.nonempty
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hft_sqrt :
      Real.sqrt ((Fintype.card V : ℝ) * convexAdjEnergyVar G α) ≤
        (Fintype.card V : ℝ) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
    have h := Real.sqrt_le_sqrt (connected_var_le_fath_tabar hG α)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h
  constructor
  · intro heq
    have heq_thm5 : convexAdjEnergy G α =
        Real.sqrt (convexAdjEnergyVar G α / (Fintype.card V : ℝ)) +
          Real.sqrt (((Fintype.card V : ℝ) - 1) *
            (convexAdjEnergyVar G α - convexAdjEnergyVar G α / (Fintype.card V : ℝ))) := by
      rw [thm_5_rhs_eq_sqrt_card_mul hn (convexAdjEnergyVar_nonneg G α)]
      exact le_antisymm (thm_5_convexAdjEnergy_le_sqrt_card_mul G α) (heq ▸ hft_sqrt)
    have hreg := (thm_5_convexAdjEnergy_eq_iff_pos_edges G
      (connected_pos_card_edgeFinset hG hcard) hα0 hα1).mp heq_thm5
    exact (connected_isRegularOfDegree_one_iff hG).mp hreg
  · intro h2
    have hreg : G.IsRegularOfDegree 1 := (connected_isRegularOfDegree_one_iff hG).mpr h2
    have heq_thm5 :
        convexAdjEnergy G α = Real.sqrt ((Fintype.card V : ℝ) * convexAdjEnergyVar G α) :=
      convexAdjEnergy_eq_of_isRegularOfDegree_one G hreg α
    have hvar : (Fintype.card V : ℝ) * convexAdjEnergyVar G α =
        (Fintype.card V : ℝ) ^ 2 *
          (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) := by
      rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hreg.degreeVariance_eq_zero,
        hreg.maxDegree_eq, hreg.minDegree_eq]
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring
    rw [heq_thm5, hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Graph-isomorphism equality characterization for `cor_thm_5_connected`: for connected `G`
with $2 \le n$ and $\alpha \in [0, 1)$, equality holds iff
`Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))`. -/
theorem cor_thm_5_connected_eq_iff_iso_top_fin_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  rw [cor_thm_5_connected_eq_iff hG hcard hα0 hα1]
  refine ⟨fun h2 ↦ ?_, fun ⟨φ⟩ ↦ (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2)⟩
  have htop := connected_eq_top_of_card_eq_two hG h2
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [htop, e.injective.ne_iff] }⟩

/-- Complete-graph equality characterization for `cor_thm_5_connected`: for connected `G` with
$2 \le n$ and $\alpha \in [0, 1)$, equality holds iff `G = ⊤ ∧ Fintype.card V = 2`. -/
theorem cor_thm_5_connected_eq_iff_top_and_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) ↔
      G = ⊤ ∧ Fintype.card V = 2 := by
  rw [cor_thm_5_connected_eq_iff hG hcard hα0 hα1]
  exact ⟨fun h2 ↦ ⟨connected_eq_top_of_card_eq_two hG h2, h2⟩, fun h ↦ h.2⟩

/-- Unrestricted connected Fath–Tabar equality characterization (including the one-vertex graph
$K_1$): for any connected `G` and $\alpha \in [0, 1)$, equality holds iff
`Fintype.card V = 1 ∨ Fintype.card V = 2`. -/
theorem cor_thm_5_connected_eq_iff_card_one_or_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) * (1 - α) ^ 2 / (Fintype.card V : ℝ) +
            α ^ 2 / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) ↔
      Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  have : Nonempty V := hG.nonempty
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h1 | h2
  · have hcard1 : Fintype.card V = 1 := by
      have := Fintype.card_pos (α := V)
      omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : G = ⊥ := Subsingleton.elim G ⊥
    subst hbot
    simp [hcard1]
  · rw [cor_thm_5_connected_eq_iff hG h2 hα0 hα1]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (by omega)⟩

/-- Regular upper bound on the $A_\alpha$-energy: for any nonempty regular graph `G` and
$\alpha \le 1$, $E(A_\alpha(G)) \le n (1 - \alpha) \sqrt{\frac{2m}{n}}$. -/
theorem cor_thm_5_regular [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegular) {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy G α ≤
      (Fintype.card V : ℝ) * (1 - α) *
        Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) := by
  rw [← isRegular_sqrt_card_mul_var hreg hα]
  exact thm_5_convexAdjEnergy_le_sqrt_card_mul G α

/-- Repaired equality characterization for `cor_thm_5_regular`: for a nonempty regular graph
`G` and $\alpha \in [0, 1)$, equality holds iff `#G.edgeFinset = 0` or `G.IsRegularOfDegree 1`
($m = 0$ or $G \cong \frac{n}{2} K_2$). -/
theorem cor_thm_5_regular_eq_iff [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegular) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) * (1 - α) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ↔
      #G.edgeFinset = 0 ∨ G.IsRegularOfDegree 1 := by
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [← isRegular_sqrt_card_mul_var hreg hα1.le,
    ← thm_5_rhs_eq_sqrt_card_mul hn (convexAdjEnergyVar_nonneg G α)]
  exact thm_5_convexAdjEnergy_eq_iff G hα0 hα1

/-- Connected specialization of `cor_thm_5_regular_eq_iff`: for a connected regular graph `G`
with $2 \le n$ and $\alpha \in [0, 1)$, equality holds iff `Fintype.card V = 2` ($G \cong K_2$).
-/
theorem cor_thm_5_connected_regular {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hreg : G.IsRegular) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjEnergy G α =
        (Fintype.card V : ℝ) * (1 - α) *
          Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ↔
      Fintype.card V = 2 := by
  have : Nonempty V := hG.nonempty
  rw [cor_thm_5_regular_eq_iff hreg hα0 hα1]
  have hm := connected_pos_card_edgeFinset hG hcard
  rw [or_iff_right (by omega)]
  exact connected_isRegularOfDegree_one_iff hG

end Corollaries

end Papers.arxiv_2304_00554
