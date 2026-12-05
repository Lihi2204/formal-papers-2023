module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.EvenCliqueKernel
public import Papers.arxiv_2306_13014.OddKernelExpansion

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Key Clique-Favoring Kernels for All `z ≥ 3` (`Proposition 3.4`)

This module completes the proof of Proposition 3.4 (`prop:key`) of *The Binomial Random Graph is a
Bad Inducer* (`arXiv:2306.13014`): for every integer `z ≥ 3`, there exists a symmetric kernel
`U_z : [0, 1] × [0, 1] → [-1, 1]` satisfying `t(K_z, U_z) + |t(G, U_z)| < 0` simultaneously for
all finite non-clique graphs `G` with minimum degree at least `2`.

The small case `z = 3` (`threeCliqueKernel`) is imported from `KeyKernelAlgebra`, the even case
`z ≥ 4` (`evenCliqueKernel`) is imported from `EvenCliqueKernel`, and the odd-`z` quadratic-form
step kernel `oddQuadKernel` together with its signed edge-incidence expansion (`Lemma 4.1`), Gauss
sum evaluation (`Fact 4.2`), and rank-`1` isolation (`Corollary 4.3`) are imported from
`OddKernelExpansion`. Here we establish the characteristic-`p` rank and congruence normalization
lemma (`Lemma 4.4`) and assemble the asymptotic `k` choice for `p ≡ 1 (mod 4)` (odd `k`) and
`p ≡ 3 (mod 4)` (`k ≡ 2 (mod 4)`).

## Main declarations

- `Papers.arxiv_2306_13014.two_le_rank_signedIncidenceMatrix`,
  `Papers.arxiv_2306_13014.rank_signedIncidenceMatrix_top_const_true`,
  `Papers.arxiv_2306_13014.rank_signedIncidenceMatrix_top_const_false`,
  `Papers.arxiv_2306_13014.exists_congr_diag_of_rank_eq_one_top`
- `Papers.arxiv_2306_13014.abs_oddQuadKernel_homDensity_le_of_ne_top`,
  `Papers.arxiv_2306_13014.oddQuadKernel_top_le_one_mod_four`,
  `Papers.arxiv_2306_13014.oddQuadKernel_top_le_three_mod_four`
- `Papers.arxiv_2306_13014.oddCliqueKernel`,
  `Papers.arxiv_2306_13014.oddCliqueKernel_mem_Icc`,
  `Papers.arxiv_2306_13014.exists_oddCliqueKernel_lt_zero`
- `Papers.arxiv_2306_13014.keyKernel`,
  `Papers.arxiv_2306_13014.keyKernel_mem_Icc`,
  `Papers.arxiv_2306_13014.keyKernel_lt_zero`,
  `Papers.arxiv_2306_13014.exists_keyKernel_lt_zero`

## Source correspondence

- `main.tex` (with `Lemma 4.1`, `Fact 4.2`, and `Corollary 4.3` in
  `OddKernelExpansion`, and `evenCliqueKernel` in `EvenCliqueKernel`):
  - `\label{lem:rank}` -> `two_le_rank_signedIncidenceMatrix`,
    `rank_signedIncidenceMatrix_top_const_true`, `rank_signedIncidenceMatrix_top_const_false`,
    `exists_congr_diag_of_rank_eq_one_top`
  - `\label{eqn:non-clique}` -> `abs_oddQuadKernel_homDensity_le_of_ne_top`
  - `\label{eqn:1mod4}` -> `oddQuadKernel_top_le_one_mod_four`
  - `\label{eqn:3mod4}` -> `oddQuadKernel_top_le_three_mod_four`
  - `\label{prop:key}` -> `oddCliqueKernel`, `oddCliqueKernel_mem_Icc`,
    `exists_oddCliqueKernel_lt_zero`, `keyKernel`, `keyKernel_mem_Icc`, `keyKernel_lt_zero`,
    `exists_keyKernel_lt_zero`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits

open scoped Matrix unitInterval

namespace Papers.arxiv_2306_13014

/-! ### 1. Rank dichotomy and congruence normalization (`Lemma 4.4`) -/

section RankLemma

/-- If `G` is a non-clique graph with minimum degree at least `2`, then for every prime `p` and
every edge-sign assignment `sgn`, `2 ≤ (signedIncidenceMatrix G p sgn).rank`. -/
theorem two_le_rank_signedIncidenceMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤)
    (p : ℕ) [Fact p.Prime] (sgn : G.edgeFinset → Bool) :
    2 ≤ (signedIncidenceMatrix G p sgn).rank := by
  have hM_symm : (signedIncidenceMatrix G p sgn).IsSymm := signedIncidenceMatrix_isSymm G p sgn
  have hM_row (i : W) : ∃ j : W, signedIncidenceMatrix G p sgn i j ≠ 0 := by
    have hpos : 0 < G.degree i :=
      lt_of_lt_of_le (by norm_num) (two_le_degree_of_two_le_natCard G hdeg i)
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [SimpleGraph.mem_neighborFinset] at hj
    refine ⟨j, ?_⟩
    rcases signedIncidenceMatrix_adj_eq_one_or_neg_one G p sgn hj with h | h <;> rw [h]
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have : Nonempty W := nonempty_of_ne_top hG
  by_contra hrk
  have hrk1 : (signedIncidenceMatrix G p sgn).rank ≤ 1 := by omega
  have hall := exists_ne_zero_entry_of_rank_le_one hM_symm hM_row hrk1
  obtain ⟨u, v, huv, hnadj⟩ := exists_not_adj_of_ne_top hG
  exact hall u v (signedIncidenceMatrix_not_adj_eq_zero G p sgn huv hnadj)

private theorem upperTriangular_mul_eq_one {K W : Type*} [CommRing K] [Fintype W] [DecidableEq W]
    (i0 : W) (u u' : W → K) (hu : ∀ j : W, u j + u' j = 0) :
    (Matrix.of fun i j : W ↦ if i = j then (1 : K) else if i = i0 then u j else 0) *
      (Matrix.of fun i j : W ↦ if i = j then (1 : K) else if i = i0 then u' j else 0) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hi : i = i0
  · subst hi
    by_cases hj : j = i
    · subst hj
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj, hkj.symm]
      · intro hj0; exact absurd (Finset.mem_univ j) hj0
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : (∑ k ∈ Finset.univ.erase i,
          (if i = k then (1 : K) else u k) *
            (if k = j then (1 : K) else if k = i then u' j else 0)) = u j := by
        rw [Finset.sum_eq_single j]
        · simp [Ne.symm hj]
        · intro k hk hkj; rw [Finset.mem_erase] at hk; simp [hk.1, hkj]
        · intro hjn; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hjn
      simp only [ite_true, Ne.symm hj, ite_false, one_mul]
      rw [hrest, add_comm, hu j]
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; simp [hki.symm, hi]
    · intro hin; exact absurd (Finset.mem_univ i) hin

private theorem exists_congr_diag_of_outer {K W : Type*} [Field K] [Fintype W] [DecidableEq W]
    (i0 : W) (v : W → K) (hv : ∀ j : W, v j = 1 ∨ v j = -1)
    {M : Matrix W W K} (hM : ∀ i j : W, M i j = v i0 * v i * v j) :
    ∃ (C : Matrix W W K) (d : W → K),
      IsUnit C ∧ Cᵀ * M * C = Matrix.diagonal d ∧ d = fun a ↦ if a = i0 then v i0 else 0 := by
  have hv_sq (x : K) (hx : x = 1 ∨ x = -1) : x * x = 1 := by
    rcases hx with rfl | rfl <;> ring
  let C : Matrix W W K :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = i0 then -(v i0 * v j) else 0
  let C' : Matrix W W K :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = i0 then v i0 * v j else 0
  have hC : IsUnit C :=
    ⟨⟨C, C', upperTriangular_mul_eq_one i0 _ _ fun j ↦ neg_add_cancel _,
      upperTriangular_mul_eq_one i0 _ _ fun j ↦ add_neg_cancel _⟩, rfl⟩
  let d : W → K := fun a ↦ if a = i0 then v i0 else 0
  have hdot (a : W) : (∑ i : W, v i * C i a) = if a = i0 then v i0 else 0 := by
    by_cases ha : a = i0
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp [C]
      · intro i _ hii; simp [C, hii]
      · intro hi0; exact absurd (Finset.mem_univ a) hi0
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : (∑ i ∈ Finset.univ.erase i0,
          v i * (if i = a then (1 : K) else if i = i0 then -(v i0 * v a) else 0)) = v a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro i hi hia; rw [Finset.mem_erase] at hi; simp [hi.1, hia]
        · intro han; exact absurd (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) han
      simp only [C, Matrix.of_apply, Ne.symm ha, ite_false, ite_true]
      rw [hrest, show v i0 * -(v i0 * v a) = -(v i0 * v i0) * v a by ring, hv_sq _ (hv i0)]
      simp [ha]
  have hdiag : Cᵀ * M * C = Matrix.diagonal d := by
    ext a b
    have hfact :
        (Cᵀ * M * C) a b = v i0 * (∑ i : W, v i * C i a) * (∑ j : W, v j * C j b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfact, hdot a, hdot b, Matrix.diagonal_apply]
    by_cases ha : a = i0 <;> by_cases hb : b = i0
    · simp [d, ha, hb, hv_sq _ (hv i0)]
    · simp [d, ha, hb, Ne.symm hb]
    · simp [d, ha, hb]
    · simp [d, ha, hb]
  exact ⟨C, d, hC, hdiag, rfl⟩

private theorem rank_const_matrix_one {W : Type*} [Fintype W] [Nonempty W]
    (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c = 1 ∨ c = -1) :
    (Matrix.of (fun _ _ : W ↦ c)).rank = 1 := by
  classical
  let w₀ : W := Classical.arbitrary W
  have hM : ∀ i j : W, (Matrix.of (fun _ _ : W ↦ c)) i j = c * c * c := by
    intro _ _; rw [Matrix.of_apply]; rcases hc with rfl | rfl <;> ring
  obtain ⟨C, d, hC, hdiag, hd⟩ := exists_congr_diag_of_outer w₀ (fun _ ↦ c) (fun _ ↦ hc) hM
  rw [← rank_eq_card_filter_diag_of_congr hC hdiag, hd]
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> simp
  have hfilt : (Finset.univ.filter fun w : W ↦ (if w = w₀ then c else 0) ≠ 0) = {w₀} := by
    ext w; simp [hc_ne]
  rw [hfilt, Finset.card_singleton]

private theorem signedIncidenceMatrix_top_diag {z : ℕ} (hz : 2 ≤ z) (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ z - 2) (c : Bool) (u : Fin z) :
    signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ c) u u =
      if c then 1 else -1 := by
  rw [signedIncidenceMatrix_apply]
  have heq :
      (∑ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset,
          if u ∈ e ∧ u ∈ e then edgeSignWeight (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ c) e else 0) =
        ∑ _e ∈ (⊤ : SimpleGraph (Fin z)).incidenceFinset u,
          if c then (1 : ZMod p) else -1 := by
    simp only [and_self, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun e he ↦ ?_
    · rw [(⊤ : SimpleGraph (Fin z)).incidenceFinset_eq_filter u]
    · rw [(⊤ : SimpleGraph (Fin z)).mem_incidenceFinset] at he
      rw [edgeSignWeight_of_mem _ p _ (SimpleGraph.mem_edgeFinset.mpr he.1)]
  have hdeg_top : ((⊤ : SimpleGraph (Fin z)).incidenceFinset u).card = z - 1 := by
    rw [(⊤ : SimpleGraph (Fin z)).card_incidenceFinset_eq_degree,
      ← (⊤ : SimpleGraph (Fin z)).card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin z)).neighborFinset u = Finset.univ.erase u := by
      ext v; simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
  rw [heq, Finset.sum_const, hdeg_top, nsmul_eq_mul]
  have hcast : ((z - 1 : ℕ) : ZMod p) = 1 := by
    rw [show z - 1 = (z - 2) + 1 by omega, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff (z - 2) p).mpr hdvd, zero_add]
  rw [hcast, one_mul]

private theorem rank_signedIncidenceMatrix_top_const {z : ℕ} (hz : 2 ≤ z) (p : ℕ)
    [Fact p.Prime] (hdvd : p ∣ z - 2) (c : Bool) :
    (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ c)).rank = 1 := by
  let val : ZMod p := if c then 1 else -1
  have hmat : signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ c) =
      Matrix.of (fun _ _ : Fin z ↦ val) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simpa [val] using signedIncidenceMatrix_top_diag hz p hdvd c u
    · have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr huv
      rw [signedIncidenceMatrix_apply_of_ne _ _ _ huv, edgeSignWeight_of_mem _ p _ hmem]
      rfl
  rw [hmat]
  have : Nonempty (Fin z) := ⟨⟨0, by omega⟩⟩
  refine rank_const_matrix_one p ?_
  cases c <;> simp [val]

/-- For `G = K_z` (`2 ≤ z`) and a prime `p ∣ z - 2`, the all-`+1` sign assignment gives a signed
incidence matrix of rank `1`. -/
theorem rank_signedIncidenceMatrix_top_const_true {z : ℕ} (hz : 2 ≤ z) (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ z - 2) :
    (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ true)).rank = 1 :=
  rank_signedIncidenceMatrix_top_const hz p hdvd true

/-- For `G = K_z` (`2 ≤ z`) and a prime `p ∣ z - 2`, the all-`-1` sign assignment gives a signed
incidence matrix of rank `1`. -/
theorem rank_signedIncidenceMatrix_top_const_false {z : ℕ} (hz : 2 ≤ z) (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ z - 2) :
    (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p (fun _ ↦ false)).rank = 1 :=
  rank_signedIncidenceMatrix_top_const hz p hdvd false

/-- For `G = K_z` (`3 ≤ z`) and a prime `p`, if `rank (signedIncidenceMatrix ⊤ p sgn) = 1`, then
there exists an invertible matrix `C` and a diagonal vector `d` supported at `0` with
`d ⟨0, _⟩ = 1 ∨ d ⟨0, _⟩ = -1` and `Cᵀ * M * C = Matrix.diagonal d`. -/
theorem exists_congr_diag_of_rank_eq_one_top {z : ℕ} (hz : 3 ≤ z) (p : ℕ) [Fact p.Prime]
    (sgn : (⊤ : SimpleGraph (Fin z)).edgeFinset → Bool)
    (hrk : (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn).rank = 1) :
    ∃ (C : Matrix (Fin z) (Fin z) (ZMod p)) (d : Fin z → ZMod p),
      IsUnit C ∧
        Cᵀ * signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn * C = Matrix.diagonal d ∧
        (d ⟨0, by omega⟩ = 1 ∨ d ⟨0, by omega⟩ = -1) ∧
        ∀ w : Fin z, w ≠ ⟨0, by omega⟩ → d w = 0 := by
  let M := signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn
  have hM_symm : M.IsSymm := signedIncidenceMatrix_isSymm _ p sgn
  have hsymm (a b : Fin z) : M a b = M b a := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hM_symm b) a
  have hcol_mem (j : Fin z) : M.col j ∈ LinearMap.range M.mulVecLin :=
    ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single]⟩
  have hoff (i j : Fin z) (hij : i ≠ j) : M i j = 1 ∨ M i j = -1 :=
    signedIncidenceMatrix_adj_eq_one_or_neg_one _ p sgn (by simp [hij])
  have hpm_ne (x : ZMod p) (hx : x = 1 ∨ x = -1) : x ≠ 0 := by
    rcases hx with rfl | rfl <;> simp
  have hpm_sq (x : ZMod p) (hx : x = 1 ∨ x = -1) : x * x = 1 := by
    rcases hx with rfl | rfl <;> ring
  have hpm_mul {x y : ZMod p} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
      x * y = 1 ∨ x * y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  have hcol_ne (j : Fin z) : M.col j ≠ 0 := by
    let a : Fin z := ⟨(j.val + 1) % z, Nat.mod_lt _ (by omega)⟩
    have haj : a ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [a] at hv
      by_cases hlt : j.val + 1 < z
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show j.val + 1 = z by omega, Nat.mod_self] at hv; omega
    intro h0
    exact hpm_ne _ (hoff a j haj) (congrFun h0 a)
  have hmul_col (u j : Fin z) : ∃ c : ZMod p, c • M.col u = M.col j := by
    have hspan :
        Submodule.span (ZMod p) ({M.col u} : Set (Fin z → ZMod p)) = LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hcol_mem u)))
        (by rw [finrank_span_singleton (hcol_ne u)]; exact hrk.le)
    exact Submodule.mem_span_singleton.mp (hspan ▸ hcol_mem j)
  have hall_pm (i j : Fin z) : M i j = 1 ∨ M i j = -1 := by
    by_cases hij : i = j
    · subst hij
      let a : Fin z := ⟨(i.val + 1) % z, Nat.mod_lt _ (by omega)⟩
      let b : Fin z := ⟨(i.val + 2) % z, Nat.mod_lt _ (by omega)⟩
      have ha_val : a.val = if i.val + 1 < z then i.val + 1 else 0 := by
        dsimp only [a]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show i.val + 1 = z by omega, Nat.mod_self]
      have hb_val : b.val = if i.val + 2 < z then i.val + 2 else i.val + 2 - z := by
        dsimp only [b]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hai : a ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; rw [ha_val] at hv; split_ifs at hv <;> omega
      have hbi : b ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hb_val] at hv; split_ifs at hv <;> omega
      have hba : b ≠ a := fun h ↦ by
        have hv := congrArg Fin.val h; rw [ha_val, hb_val] at hv; split_ifs at hv <;> omega
      obtain ⟨c, hc⟩ := hmul_col a i
      have hcb : c * M b a = M b i := congrFun hc b
      have hci : c * M i a = M i i := congrFun hc i
      have hc_eq : c = M b i * M b a := by
        calc c = c * (M b a * M b a) := by rw [hpm_sq _ (hoff b a hba), mul_one]
          _ = (c * M b a) * M b a := by ring
          _ = M b i * M b a := by rw [hcb]
      rw [← hci, hc_eq]
      exact hpm_mul (hpm_mul (hoff b i hbi) (hoff b a hba)) (hoff i a hai.symm)
    · exact hoff i j hij
  let i0 : Fin z := ⟨0, by omega⟩
  let v : Fin z → ZMod p := fun j ↦ M i0 j
  have hv_pm (j : Fin z) : v j = 1 ∨ v j = -1 := hall_pm i0 j
  have hM_outer (i j : Fin z) : M i j = v i0 * v i * v j := by
    obtain ⟨c, hc⟩ := hmul_col i0 i
    have hc0 : c * M i0 i0 = M i0 i := congrFun hc i0
    have hcj : c * M j i0 = M j i := congrFun hc j
    have hc_eq : c = v i * v i0 := by
      calc c = c * (v i0 * v i0) := by rw [hpm_sq _ (hv_pm i0), mul_one]
        _ = (c * M i0 i0) * v i0 := by simp [v, mul_assoc]
        _ = v i * v i0 := by rw [hc0]
    rw [hsymm i j, ← hcj, hc_eq, hsymm j i0]
    change (v i * v i0) * v j = v i0 * v i * v j
    ring
  obtain ⟨C, d, hC, hdiag, hd⟩ := exists_congr_diag_of_outer i0 v hv_pm hM_outer
  refine ⟨C, d, hC, hdiag, ?_, fun w hw ↦ ?_⟩
  · change d i0 = 1 ∨ d i0 = -1
    simpa [hd] using hv_pm i0
  · rw [hd]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hw

end RankLemma

/-! ### 2. Asymptotic estimates and `Proposition 3.4` (`prop:key`) -/

section PropositionKey

private theorem exists_nonsquare_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ s : ZMod p, s ≠ 0 ∧ legendreSym p (s.val : ℤ) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨s, hs⟩ := FiniteField.exists_nonsquare hchar
  have hs0 : s ≠ 0 := by rintro rfl; exact hs IsSquare.zero
  refine ⟨s, hs0, ?_⟩
  simpa [legendreSym] using quadraticChar_neg_one_iff_not_isSquare.mpr hs

/-- If `G` is a non-clique graph with minimum degree at least `2`, `p` is an odd prime, `s ≠ 0`,
and `k : ℕ`, then `|t(G, oddQuadKernel p s k)| ≤ (p : ℝ)⁻¹ ^ k`. -/
theorem abs_oddQuadKernel_homDensity_le_of_ne_top {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s : ZMod p) (hs : s ≠ 0) (k : ℕ) :
    |kernelHomDensity G (oddQuadKernel p s k)| ≤ (p : ℝ)⁻¹ ^ k := by
  classical
  have hbot : G ≠ ⊥ := ne_bot_of_ne_top_of_two_le_degree hdeg hG
  have hedge : G.edgeFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hbot
    ext u v
    simpa [SimpleGraph.mem_edgeFinset] using congrArg (s(u, v) ∈ ·) hempty
  have hp_inv2 : Invertible (2 : ZMod p) :=
    ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp))).invertible
  choose C d hC hdiag using fun sgn : G.edgeFinset → Bool ↦
    (signedIncidenceMatrix_isSymm G p sgn).exists_isUnit_transpose_mul_mul_eq_diagonal
  have hbound := norm_oddQuadKernel_homDensity_sub_rank_one_le G hedge p hp s hs k C d hC hdiag
  have hempty_filter :
      Finset.univ.filter (fun sgn : G.edgeFinset → Bool ↦
        (signedIncidenceMatrix G p sgn).rank = 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro sgn hsgn
    have h2 := two_le_rank_signedIncidenceMatrix G hdeg hG p sgn
    have h1 := (Finset.mem_filter.mp hsgn).2
    omega
  rw [hempty_filter, Finset.sum_empty, sub_zero, norm_mul, Complex.norm_pow,
    Complex.norm_ofNat, Complex.norm_real] at hbound
  have hpos_le : (2 : ℝ) ^ G.edgeFinset.card * |kernelHomDensity G (oddQuadKernel p s k)| ≤
      (2 : ℝ) ^ G.edgeFinset.card * (p : ℝ)⁻¹ ^ k := by
    simpa [Real.norm_eq_abs] using hbound
  exact le_of_mul_le_mul_left hpos_le (by positivity)

private theorem rank_one_sgn_term_factor {z : ℕ} (hz : 3 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (s : ZMod p) (hs : s ≠ 0) (hs_leg : legendreSym p (s.val : ℤ) = -1)
    (k : ℕ) (d : Fin z → ZMod p) (hd0 : d ⟨0, by omega⟩ = 1 ∨ d ⟨0, by omega⟩ = -1)
    (hdw : ∀ w : Fin z, w ≠ ⟨0, by omega⟩ → d w = 0) :
    (∏ w ∈ Finset.univ.filter (fun w : Fin z ↦ d w ≠ 0),
        ((ZMod.quadGaussSum ((d w * s).val : ℤ) p : ℂ) / p) ^ k) =
      (((-(legendreSym p ((d ⟨0, by omega⟩).val : ℤ) : ℤ) : ℂ) *
        ZMod.quadGaussSum 1 p) / p) ^ k ∧
      (legendreSym p ((d ⟨0, by omega⟩).val : ℤ) = 1 ∨
        legendreSym p ((d ⟨0, by omega⟩).val : ℤ) = -1) ∧
      (p % 4 = 1 → legendreSym p ((d ⟨0, by omega⟩).val : ℤ) = 1) := by
  let i0 : Fin z := ⟨0, by omega⟩
  have hd0_ne : d i0 ≠ 0 := by rcases hd0 with h | h <;> rw [h] <;> simp
  have hfilt : (Finset.univ.filter fun w : Fin z ↦ d w ≠ 0) = {i0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ by_contra fun hne ↦ hw (hdw w hne), fun hw ↦ hw ▸ hd0_ne⟩
  have hμ : (((d i0 * s).val : ℤ) : ZMod p) ≠ 0 := by simpa using mul_ne_zero hd0_ne hs
  obtain ⟨hg, _, _⟩ := quadGaussSum_eq_legendreSym_mul hp2 hμ
  have hchar_mul :
      legendreSym p ((d i0 * s).val : ℤ) =
        legendreSym p ((d i0).val : ℤ) * legendreSym p (s.val : ℤ) := by
    rw [legendreSym, legendreSym, legendreSym, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, map_mul]
  have hleg_neg1 : legendreSym p ((-1 : ZMod p).val : ℤ) = if p % 4 = 1 then 1 else -1 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val, quadraticChar_neg_one hchar,
      ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
    rw [hp_odd]
    simp
  have hleg1 : legendreSym p ((1 : ZMod p).val : ℤ) = 1 := by
    rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val, map_one]
  refine ⟨?_, ?_, fun hp4 ↦ ?_⟩
  · rw [hfilt, Finset.prod_singleton, hg, hchar_mul, hs_leg]
    congr 2; push_cast; ring
  · rcases hd0 with h | h
    · left; rw [h, hleg1]
    · rw [h, hleg_neg1]; split_ifs <;> simp
  · rcases hd0 with h | h
    · rw [h, hleg1]
    · rw [h, hleg_neg1]; simp [hp4]

private theorem rank_one_sgn_term_one_mod_four {z : ℕ} (hz : 3 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) (s : ZMod p) (hs : s ≠ 0) (hs_leg : legendreSym p (s.val : ℤ) = -1)
    {k : ℕ} (hk : Odd k) (d : Fin z → ZMod p)
    (hd0 : d ⟨0, by omega⟩ = 1 ∨ d ⟨0, by omega⟩ = -1)
    (hdw : ∀ w : Fin z, w ≠ ⟨0, by omega⟩ → d w = 0) :
    (∏ w ∈ Finset.univ.filter (fun w : Fin z ↦ d w ≠ 0),
        ((ZMod.quadGaussSum ((d w * s).val : ℤ) p : ℂ) / p) ^ k) =
      -((Real.sqrt p)⁻¹ ^ k : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hprod, _, hleg1⟩ := rank_one_sgn_term_factor hz p hp2 s hs hs_leg k d hd0 hdw
  obtain ⟨_, hg1, _⟩ := quadGaussSum_eq_legendreSym_mul hp2 (by simp : ((1 : ℤ) : ZMod p) ≠ 0)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp_pos).ne'
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp_pos.le
  rw [hprod, hleg1 hp4, hg1 hp4]
  have hdiv : (-((1 : ℤ) : ℂ) * (Real.sqrt p : ℂ)) / (p : ℂ) = -((Real.sqrt p)⁻¹ : ℂ) := by
    rw [← hsq]; push_cast; field_simp [hsqrt_ne]
  rw [hdiv, hk.neg_pow]
  push_cast
  rfl

private theorem rank_one_sgn_term_three_mod_four {z : ℕ} (hz : 3 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 3) (s : ZMod p) (hs : s ≠ 0) (hs_leg : legendreSym p (s.val : ℤ) = -1)
    {k : ℕ} (hk : k % 4 = 2) (d : Fin z → ZMod p)
    (hd0 : d ⟨0, by omega⟩ = 1 ∨ d ⟨0, by omega⟩ = -1)
    (hdw : ∀ w : Fin z, w ≠ ⟨0, by omega⟩ → d w = 0) :
    (∏ w ∈ Finset.univ.filter (fun w : Fin z ↦ d w ≠ 0),
        ((ZMod.quadGaussSum ((d w * s).val : ℤ) p : ℂ) / p) ^ k) =
      -((Real.sqrt p)⁻¹ ^ k : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hprod, hleg_pm, _⟩ := rank_one_sgn_term_factor hz p hp2 s hs hs_leg k d hd0 hdw
  obtain ⟨_, _, hg3⟩ := quadGaussSum_eq_legendreSym_mul hp2 (by simp : ((1 : ℤ) : ZMod p) ≠ 0)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp_pos).ne'
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp_pos.le
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = 2 * (2 * t + 1) := ⟨k / 4, by omega⟩
  rw [hprod, hg3 hp4]
  rcases hleg_pm with hd1 | hd1 <;> rw [hd1]
  · have hval :
        (-((1 : ℤ) : ℂ) * (Complex.I * (Real.sqrt p : ℂ))) / (p : ℂ) =
          (-Complex.I) * ((Real.sqrt p)⁻¹ : ℂ) := by
      rw [← hsq]; push_cast; field_simp [hsqrt_ne]
    rw [hval, mul_pow, pow_mul (-Complex.I) 2 (2 * t + 1), neg_sq, Complex.I_sq,
      Odd.neg_one_pow ⟨t, rfl⟩, neg_one_mul]
    push_cast
    rfl
  · have hval :
        (-((-1 : ℤ) : ℂ) * (Complex.I * (Real.sqrt p : ℂ))) / (p : ℂ) =
          Complex.I * ((Real.sqrt p)⁻¹ : ℂ) := by
      rw [← hsq]; push_cast; field_simp [hsqrt_ne]
    rw [hval, mul_pow, pow_mul Complex.I 2 (2 * t + 1), Complex.I_sq,
      Odd.neg_one_pow ⟨t, rfl⟩, neg_one_mul]
    push_cast
    rfl

private theorem top_homDensity_rank_one_bound {z : ℕ} (hz : 5 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hdvd : p ∣ z - 2) (s : ZMod p) (hs : s ≠ 0)
    (hs_leg : legendreSym p (s.val : ℤ) = -1) (k : ℕ)
    (hk_case : (p % 4 = 1 ∧ Odd k) ∨ (p % 4 = 3 ∧ k % 4 = 2)) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) ≤
      ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
        (-2 * (Real.sqrt p)⁻¹ ^ k) + (p : ℝ)⁻¹ ^ k := by
  classical
  have hz3 : 3 ≤ z := by omega
  have hedge : (⊤ : SimpleGraph (Fin z)).edgeFinset.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hp_inv2 : Invertible (2 : ZMod p) :=
    ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp))).invertible
  have hchoice (sgn : (⊤ : SimpleGraph (Fin z)).edgeFinset → Bool) :
      ∃ (C : Matrix (Fin z) (Fin z) (ZMod p)) (d : Fin z → ZMod p),
        IsUnit C ∧
          Cᵀ * signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn * C = Matrix.diagonal d ∧
          ((signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn).rank = 1 →
            (d ⟨0, by omega⟩ = 1 ∨ d ⟨0, by omega⟩ = -1) ∧
            ∀ w : Fin z, w ≠ ⟨0, by omega⟩ → d w = 0) := by
    by_cases hrk : (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn).rank = 1
    · obtain ⟨C, d, hC, hdiag, hd0, hdw⟩ := exists_congr_diag_of_rank_eq_one_top hz3 p sgn hrk
      exact ⟨C, d, hC, hdiag, fun _ ↦ ⟨hd0, hdw⟩⟩
    · obtain ⟨C, d, hC, hdiag⟩ :=
        (signedIncidenceMatrix_isSymm _ p sgn).exists_isUnit_transpose_mul_mul_eq_diagonal
      exact ⟨C, d, hC, hdiag, fun h ↦ absurd h hrk⟩
  choose C d hC hdiag hprop using hchoice
  have hbound := norm_oddQuadKernel_homDensity_sub_rank_one_le
    (⊤ : SimpleGraph (Fin z)) hedge p hp s hs k C d hC hdiag
  let rkOne := Finset.univ.filter fun sgn : (⊤ : SimpleGraph (Fin z)).edgeFinset → Bool ↦
    (signedIncidenceMatrix (⊤ : SimpleGraph (Fin z)) p sgn).rank = 1
  have hsgn_term (sgn : (⊤ : SimpleGraph (Fin z)).edgeFinset → Bool) (hsgn : sgn ∈ rkOne) :
      (∏ w ∈ Finset.univ.filter (fun w : Fin z ↦ d sgn w ≠ 0),
          ((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k) =
        -((Real.sqrt p)⁻¹ ^ k : ℂ) := by
    obtain ⟨hd0, hdw⟩ := hprop sgn (Finset.mem_filter.mp hsgn).2
    rcases hk_case with ⟨hp4, hk_odd⟩ | ⟨hp4, hk_mod4⟩
    · exact rank_one_sgn_term_one_mod_four hz3 p hp4 s hs hs_leg hk_odd (d sgn) hd0 hdw
    · exact rank_one_sgn_term_three_mod_four hz3 p hp4 s hs hs_leg hk_mod4 (d sgn) hd0 hdw
  have hsum_sgn :
      (∑ sgn ∈ rkOne, ∏ w ∈ Finset.univ.filter (fun w : Fin z ↦ d sgn w ≠ 0),
          ((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k) =
        (-((rkOne.card : ℝ) * (Real.sqrt p)⁻¹ ^ k) : ℝ) := by
    rw [Finset.sum_congr rfl hsgn_term, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_sgn] at hbound
  have hsub_eq :
      (2 : ℂ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card *
            (kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) : ℂ) -
          ((-((rkOne.card : ℝ) * (Real.sqrt p)⁻¹ ^ k) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card *
            kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) -
            (-((rkOne.card : ℝ) * (Real.sqrt p)⁻¹ ^ k)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hupper :
      (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card *
          kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) ≤
        -((rkOne.card : ℝ) * (Real.sqrt p)⁻¹ ^ k) +
          (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card * (p : ℝ)⁻¹ ^ k := by
    linarith [(abs_le.mp hbound).2]
  have hcard_ge2 : 2 ≤ rkOne.card := by
    have ht_mem : (fun _ : (⊤ : SimpleGraph (Fin z)).edgeFinset ↦ true) ∈ rkOne :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rank_signedIncidenceMatrix_top_const_true (by omega) p hdvd⟩
    have hf_mem : (fun _ : (⊤ : SimpleGraph (Fin z)).edgeFinset ↦ false) ∈ rkOne :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rank_signedIncidenceMatrix_top_const_false (by omega) p hdvd⟩
    have hne : (fun _ : (⊤ : SimpleGraph (Fin z)).edgeFinset ↦ true) ≠
        (fun _ : (⊤ : SimpleGraph (Fin z)).edgeFinset ↦ false) := by
      obtain ⟨e, he⟩ := hedge
      exact fun h ↦ by simpa using congrFun h ⟨e, he⟩
    calc 2 = ({(fun _ ↦ true), (fun _ ↦ false)} : Finset _).card :=
          (Finset.card_pair hne).symm
      _ ≤ rkOne.card := Finset.card_le_card (by simp [Finset.insert_subset_iff, ht_mem, hf_mem])
  have hsqrt_nonneg : 0 ≤ (Real.sqrt p)⁻¹ ^ k := by positivity
  have hle2 : -((rkOne.card : ℝ) * (Real.sqrt p)⁻¹ ^ k) ≤ -2 * (Real.sqrt p)⁻¹ ^ k := by
    have : (2 : ℝ) ≤ rkOne.card := by exact_mod_cast hcard_ge2
    nlinarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card := by positivity
  have hdiv := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card *
      kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) ≤
    -2 * (Real.sqrt p)⁻¹ ^ k +
      (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card * (p : ℝ)⁻¹ ^ k by linarith)
    (inv_nonneg.mpr h2pos.le)
  have hlhs :
      ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
          ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card *
            kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k)) =
        kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) := by
    rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  have hrhs :
      ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
          (-2 * (Real.sqrt p)⁻¹ ^ k +
            (2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card * (p : ℝ)⁻¹ ^ k) =
        ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
          (-2 * (Real.sqrt p)⁻¹ ^ k) + (p : ℝ)⁻¹ ^ k := by
    rw [mul_add]; congr 1; rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  rwa [hlhs, hrhs] at hdiv

/-- For `z ≥ 5`, a prime `p ∣ z - 2` with `p % 4 = 1`, a nonzero quadratic nonresidue `s`, and
odd `k`, `t(K_z, oddQuadKernel p s k)` satisfies the `(1 mod 4)` rank-`1` upper bound. -/
theorem oddQuadKernel_top_le_one_mod_four {z : ℕ} (hz : 5 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) (hdvd : p ∣ z - 2) (s : ZMod p) (hs : s ≠ 0)
    (hs_leg : legendreSym p (s.val : ℤ) = -1) {k : ℕ} (hk : Odd k) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) ≤
      ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
        (-2 * (Real.sqrt p)⁻¹ ^ k) + (p : ℝ)⁻¹ ^ k :=
  top_homDensity_rank_one_bound hz p (by omega) hdvd s hs hs_leg k (Or.inl ⟨hp4, hk⟩)

/-- For `z ≥ 5`, a prime `p ∣ z - 2` with `p % 4 = 3`, a nonzero quadratic nonresidue `s`, and
`k % 4 = 2`, `t(K_z, oddQuadKernel p s k)` satisfies the `(3 mod 4)` rank-`1` upper bound. -/
theorem oddQuadKernel_top_le_three_mod_four {z : ℕ} (hz : 5 ≤ z) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 3) (hdvd : p ∣ z - 2) (s : ZMod p) (hs : s ≠ 0)
    (hs_leg : legendreSym p (s.val : ℤ) = -1) {k : ℕ} (hk : k % 4 = 2) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddQuadKernel p s k) ≤
      ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
        (-2 * (Real.sqrt p)⁻¹ ^ k) + (p : ℝ)⁻¹ ^ k :=
  top_homDensity_rank_one_bound hz p (by omega) hdvd s hs hs_leg k (Or.inr ⟨hp4, hk⟩)

private def oddKeyPrime (z : ℕ) : ℕ := (z - 2).minFac

private theorem oddKeyPrime_prime {z : ℕ} (hz : 5 ≤ z) : (oddKeyPrime z).Prime :=
  Nat.minFac_prime (by omega)

private theorem oddKeyPrime_odd {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) : Odd (oddKeyPrime z) := by
  obtain ⟨m, hm⟩ := hodd
  exact Odd.of_dvd_nat ⟨m - 1, by omega⟩ (Nat.minFac_dvd (z - 2))

private theorem oddKeyPrime_ne_two {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) : oddKeyPrime z ≠ 2 :=
  fun h2 ↦ Nat.not_odd_iff.mpr rfl (h2 ▸ oddKeyPrime_odd hz hodd)

private noncomputable def oddKeyNonresidue {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) :
    ZMod (oddKeyPrime z) :=
  let _ : Fact (oddKeyPrime z).Prime := ⟨oddKeyPrime_prime hz⟩
  Classical.choose (exists_nonsquare_zmod (oddKeyPrime z) (oddKeyPrime_ne_two hz hodd))

private theorem oddKeyNonresidue_spec {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) :
    oddKeyNonresidue hz hodd ≠ 0 ∧
      let _ : Fact (oddKeyPrime z).Prime := ⟨oddKeyPrime_prime hz⟩
      legendreSym (oddKeyPrime z) ((oddKeyNonresidue hz hodd).val : ℤ) = -1 := by
  let _ : Fact (oddKeyPrime z).Prime := ⟨oddKeyPrime_prime hz⟩
  exact Classical.choose_spec
    (exists_nonsquare_zmod (oddKeyPrime z) (oddKeyPrime_ne_two hz hodd))

private def oddKeyDim (z : ℕ) : ℕ :=
  if oddKeyPrime z % 4 = 1 then 2 * (z.choose 2 + 1) + 1 else 4 * (z.choose 2 + 1) + 2

/-- The explicit odd-clique kernel `U_z` for odd `z ≥ 5`. -/
def oddCliqueKernel {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) : SymmKernel I (volume : Measure I) :=
  @oddQuadKernel (oddKeyPrime z) ⟨(oddKeyPrime_prime hz).ne_zero⟩
    (oddKeyNonresidue hz hodd) (oddKeyDim z)

/-- `oddCliqueKernel` takes values in `[-1, 1]`. -/
theorem oddCliqueKernel_mem_Icc {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) (x y : I) :
    oddCliqueKernel hz hodd x y ∈ Set.Icc (-1 : ℝ) 1 :=
  @oddQuadKernel_mem_Icc (oddKeyPrime z) ⟨(oddKeyPrime_prime hz).ne_zero⟩
    (oddKeyNonresidue hz hodd) (oddKeyDim z) x y

/-- For every odd `z ≥ 5`, `oddCliqueKernel hz hodd` satisfies
`t(K_z, U_z) + |t(G, U_z)| < 0` simultaneously for all non-clique graphs `G` with minimum
degree at least `2`. -/
theorem exists_oddCliqueKernel_lt_zero {z : ℕ} (hz : 5 ≤ z) (hodd : Odd z) {W : Type*}
    [Fintype W] (G : SimpleGraph W) (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v))
    (hG : G ≠ ⊤) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddCliqueKernel hz hodd) +
      |kernelHomDensity G (oddCliqueKernel hz hodd)| < 0 := by
  let p := oddKeyPrime z
  have hp_prime : p.Prime := oddKeyPrime_prime hz
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := oddKeyPrime_odd hz hodd
  have hp2 : p ≠ 2 := oddKeyPrime_ne_two hz hodd
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hdvd : p ∣ z - 2 := Nat.minFac_dvd (z - 2)
  let s := oddKeyNonresidue hz hodd
  obtain ⟨hs, hs_leg⟩ := oddKeyNonresidue_spec hz hodd
  let k := oddKeyDim z
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨m, hm⟩ := hp_odd; omega
  have htop :
      kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddCliqueKernel hz hodd) ≤
        ((2 : ℝ) ^ (⊤ : SimpleGraph (Fin z)).edgeFinset.card)⁻¹ *
          (-2 * (Real.sqrt p)⁻¹ ^ k) + (p : ℝ)⁻¹ ^ k := by
    rcases hmod4 with hp4 | hp4
    · have hk_odd : Odd k := by
        dsimp only [k, oddKeyDim]
        simp only [show oddKeyPrime z % 4 = 1 from hp4, ite_true]
        exact ⟨z.choose 2 + 1, rfl⟩
      simpa [oddCliqueKernel] using
        oddQuadKernel_top_le_one_mod_four hz p hp4 hdvd s hs hs_leg hk_odd
    · have hk_mod4 : k % 4 = 2 := by
        dsimp only [k, oddKeyDim]
        simp only [show oddKeyPrime z % 4 ≠ 1 by omega, ite_false]
        omega
      simpa [oddCliqueKernel] using
        oddQuadKernel_top_le_three_mod_four hz p hp4 hdvd s hs hs_leg hk_mod4
  have hnon :
      |kernelHomDensity G (oddCliqueKernel hz hodd)| ≤ (p : ℝ)⁻¹ ^ k := by
    simpa [oddCliqueKernel] using
      abs_oddQuadKernel_homDensity_le_of_ne_top G hdeg hG p hp2 s hs k
  have he_card : (⊤ : SimpleGraph (Fin z)).edgeFinset.card = z.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hk_ge : 2 * (z.choose 2 + 1) ≤ k := by dsimp only [k, oddKeyDim]; split_ifs <;> omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
    simpa using Real.sqrt_le_sqrt hp1
  have hsqrt_pow_gt : (2 : ℝ) ^ z.choose 2 < (Real.sqrt p) ^ k := by
    have h1 : (2 : ℝ) ^ z.choose 2 < (3 : ℝ) ^ (z.choose 2 + 1) := by
      calc (2 : ℝ) ^ z.choose 2
          < 2 * (2 : ℝ) ^ z.choose 2 := by
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (z.choose 2)]
        _ = (2 : ℝ) ^ (z.choose 2 + 1) := by rw [pow_succ']
        _ ≤ (3 : ℝ) ^ (z.choose 2 + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (3 : ℝ) ^ (z.choose 2 + 1) = (Real.sqrt 3) ^ (2 * (z.choose 2 + 1)) := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    have h3 :
        (Real.sqrt 3) ^ (2 * (z.choose 2 + 1)) ≤ (Real.sqrt p) ^ (2 * (z.choose 2 + 1)) :=
      pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hp3)) _
    exact h1.trans_le (h2.symm ▸ h3.trans (pow_le_pow_right₀ hsqrt_ge1 hk_ge))
  have hsum_le :
      kernelHomDensity (⊤ : SimpleGraph (Fin z)) (oddCliqueKernel hz hodd) +
        |kernelHomDensity G (oddCliqueKernel hz hodd)| ≤
        ((2 : ℝ) ^ z.choose 2)⁻¹ * (-2 * (Real.sqrt p)⁻¹ ^ k) + 2 * (p : ℝ)⁻¹ ^ k := by
    rw [he_card] at htop; linarith
  have hsqrt_inv_sq : (p : ℝ)⁻¹ ^ k = (Real.sqrt p)⁻¹ ^ k * (Real.sqrt p)⁻¹ ^ k := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt hp_pos.le]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ z.choose 2 := by positivity
  have hinv_lt : (2 : ℝ) ^ z.choose 2 * (Real.sqrt p)⁻¹ ^ k < 1 := by
    rw [inv_pow, mul_inv_lt_iff₀ (pow_pos (Real.sqrt_pos.mpr hp_pos) k), one_mul]
    exact hsqrt_pow_gt
  have hfactor :
      ((2 : ℝ) ^ z.choose 2)⁻¹ * (-2 * (Real.sqrt p)⁻¹ ^ k) + 2 * (p : ℝ)⁻¹ ^ k =
        2 * ((2 : ℝ) ^ z.choose 2)⁻¹ * (Real.sqrt p)⁻¹ ^ k *
          ((2 : ℝ) ^ z.choose 2 * (Real.sqrt p)⁻¹ ^ k - 1) := by
    rw [hsqrt_inv_sq]; field_simp [h2m_pos.ne']; ring
  exact hsum_le.trans_lt
    (hfactor ▸ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hinv_lt))

/-- Explicit key clique-favoring kernel `U_z : [0, 1] × [0, 1] → [-1, 1]` for every `z : ℕ`. -/
def keyKernel (z : ℕ) : SymmKernel I (volume : Measure I) :=
  if z = 3 then threeCliqueKernel
  else if Even z then evenCliqueKernel
  else if h : 5 ≤ z ∧ Odd z then oddCliqueKernel h.1 h.2
  else threeCliqueKernel

/-- `keyKernel z` takes values in `[-1, 1]` for all `z : ℕ`. -/
theorem keyKernel_mem_Icc (z : ℕ) (x y : I) : keyKernel z x y ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [keyKernel]
  split_ifs with h3 hev h5
  · exact threeCliqueKernel_mem_Icc x y
  · exact evenCliqueKernel_mem_Icc x y
  · exact oddCliqueKernel_mem_Icc h5.1 h5.2 x y
  · exact threeCliqueKernel_mem_Icc x y

/-- For every `z ≥ 3` and every finite non-clique graph `G` with minimum degree at least `2`,
`keyKernel z` satisfies `t(K_z, keyKernel z) + |t(G, keyKernel z)| < 0`. -/
theorem keyKernel_lt_zero {z : ℕ} (hz : 3 ≤ z) {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (keyKernel z) +
      |kernelHomDensity G (keyKernel z)| < 0 := by
  dsimp only [keyKernel]
  split_ifs with h3 hev h5
  · subst h3; exact exists_threeCliqueKernel_lt_zero G hdeg hG
  · exact exists_evenCliqueKernel_lt_zero (by omega) hev G hdeg hG
  · exact exists_oddCliqueKernel_lt_zero h5.1 h5.2 G hdeg hG
  · exfalso
    have hodd : Odd z := Nat.not_even_iff_odd.mp hev
    have hz5 : 5 ≤ z := by
      rcases eq_or_lt_of_le hz with h | h
      · exact absurd h.symm h3
      · have hne4 : z ≠ 4 := fun h4 ↦ hev (h4 ▸ ⟨2, rfl⟩)
        omega
    exact h5 ⟨hz5, hodd⟩

/-- For every `z ≥ 3`, there exists a symmetric kernel `U : [0, 1] × [0, 1] → [-1, 1]` such that
`t(K_z, U) + |t(G, U)| < 0`, simultaneously for all non-clique graphs `G` with minimum degree at
least `2`. -/
theorem exists_keyKernel_lt_zero.{u} {z : ℕ} (hz : 3 ≤ z) :
    ∃ U : SymmKernel I (volume : Measure I),
      (∀ x y : I, U x y ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
          (∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) → G ≠ ⊤ →
            kernelHomDensity (⊤ : SimpleGraph (Fin z)) U + |kernelHomDensity G U| < 0 :=
  ⟨keyKernel z, keyKernel_mem_Icc z, fun G hdeg hG ↦ keyKernel_lt_zero hz G hdeg hG⟩

end PropositionKey

end Papers.arxiv_2306_13014
