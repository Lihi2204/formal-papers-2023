module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import Papers.arxiv_2302_14414.DirectSums
public import PaperLib.Analysis.NormedSpace.BourgainSlice
public import Mathlib.Analysis.Convex.Uniform
public import TauCeti.Analysis.Normed.Lp.Basic

import Papers.arxiv_2302_14414.WeakSSD2P
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Failure and Partial Recovery of Weak Characterizations for $\mathrm{SSD2P}_\kappa$

This module formalizes Section 2.3 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`):

- `Papers.arxiv_2302_14414.c0_sum_not_uniformConvex_of_relWeaklyOpen_ssd2p`: if a countable
  $c_0$-direct sum $c_0(\mathbb{N}, X_n)$ of Banach spaces satisfies the countable relatively
  weakly open characterization of $\mathrm{SSD2P}$, then at least one factor $X_p$ fails to be
  uniformly convex (Theorem 2.9).
- `Papers.arxiv_2302_14414.example_c0_sum_lp_not_hasTransfiniteASSD2P`: for $\kappa > \aleph_0$,
  $c_0(\mathbb{N}, \ell_{n+2}(\kappa))$ enjoys $\mathrm{SSD2P}_\kappa$, fails the countable
  relatively weakly open characterization, and fails $\mathrm{1\text{-}ASSD2P}_\kappa$
  (Remark 2.5, and `\label{subsection: some more remarks}`).
- `Papers.arxiv_2302_14414.example_lp_infty_net_characterization`: $\ell_\infty(\kappa)$ satisfies
  the net characterization on its entire unit sphere (cardinality $2^\kappa$) even though it fails
  $\mathrm{SSD2P}_{\kappa^+}$ (Example 2.10).
- `Papers.arxiv_2302_14414.hasTransfiniteASSD2P_imp_relWeaklyOpen`,
  `Papers.arxiv_2302_14414.relWeaklyOpen_imp_net_characterization`, and
  `Papers.arxiv_2302_14414.not_net_characterization_imp_relWeaklyOpen`: the one-way implication
  chain `(i) → (ii) → (iii)` for $\mathrm{1\text{-}ASSD2P}_\kappa$ and the failure of
  `(iii) → (ii)` (Proposition 2.11).
- `Papers.arxiv_2302_14414.c0_sum_relWeaklyOpen_ssd2p_nonvacuous`: non-vacuity witness
  inhabiting the hypothesis of Theorem 2.9 on a countable $c_0$-direct sum.

## Source correspondence

- `main.tex`, `\label{remark: c_0 sum not assd2p}` (lines 238–240)
  and `\label{subsection: some more remarks}` (lines 293–386).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Cardinal ENNReal Topology

namespace Papers.arxiv_2302_14414

universe u

/-! ### Theorem 2.9 -/

section TheoremC0UniformConvex

private lemma exists_sphere_eval_ge_of_unit {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : E) 1, r < f x := by
  let r' : ℝ := max r 0
  obtain ⟨w, hw⟩ :=
    f.exists_mul_lt_of_lt_opNorm (le_max_right r 0) (by rw [hf]; exact max_lt hr zero_lt_one)
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨(sgn * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfx : f ((sgn * ‖w‖⁻¹) • w) = |f w| * ‖w‖⁻¹ := by
      rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans_lt (hfx ▸ hlt)

private lemma exists_ball_eval_gt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ v ∈ Metric.closedBall (0 : E) 1, r < f v := by
  obtain ⟨v, hv_sph, hfv⟩ := exists_sphere_eval_ge_of_unit hf hr
  exact ⟨v, mem_closedBall_zero_iff.mpr (le_of_eq (by simpa using hv_sph)), hfv⟩

private lemma norm_sum_c0Single_le {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] {s : Finset ℕ} {v : ∀ n, X n} (hv : ∀ n ∈ s, ‖v n‖ ≤ 1) :
    ‖∑ n ∈ s, C0DirectSum.single (𝕜 := ℝ) n (v n)‖ ≤ 1 := by
  refine (C0DirectSum.norm_le_iff zero_le_one).2 fun k ↦ ?_
  rw [C0DirectSum.sum_apply]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k]
    · simpa using hv k hk
    · intro n _ hnk; exact C0DirectSum.single_eq_of_ne (Ne.symm hnk) (v n)
    · intro habs; exact absurd hk habs
  · rw [Finset.sum_eq_zero fun n hn ↦ C0DirectSum.single_eq_of_ne
        (fun h : k = n ↦ hk (h ▸ hn)) (v n), norm_zero]
    exact zero_le_one

private noncomputable def weightedC0Functional {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] (c : ℕ → ℝ) (hc_nonneg : ∀ k, 0 ≤ c k)
    (hc_summ : Summable c) (f : ∀ k, StrongDual ℝ (X k)) (hf_norm : ∀ k, ‖f k‖ ≤ 1) :
    StrongDual ℝ (C0DirectSum ℝ X) :=
  have hterm (z : C0DirectSum ℝ X) (k : ℕ) : |c k * f k (z k)| ≤ c k * ‖z‖ := by
    rw [abs_mul, abs_of_nonneg (hc_nonneg k)]
    have hfk : |f k (z k)| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact ((f k).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (hf_norm k) (norm_nonneg _)).trans
          (by rw [one_mul]; exact C0DirectSum.norm_apply_le_norm z k))
    exact mul_le_mul_of_nonneg_left hfk (hc_nonneg k)
  have hsumm (z : C0DirectSum ℝ X) : Summable (fun k : ℕ ↦ c k * f k (z k)) :=
    Summable.of_norm_bounded (hc_summ.mul_right ‖z‖) fun k ↦ by
      simpa only [Real.norm_eq_abs] using hterm z k
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ, c k * f k (x k)
      map_add' := fun x y ↦ by
        simp only [C0DirectSum.add_apply, map_add, mul_add]
        exact (hsumm x).tsum_add (hsumm y)
      map_smul' := fun r x ↦ by
        simp only [C0DirectSum.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        have hmul : ∀ k : ℕ, c k * (r * f k (x k)) = r * (c k * f k (x k)) := fun k ↦ by ring
        simp_rw [hmul, tsum_mul_left] }
    (∑' k : ℕ, c k) fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∑' k : ℕ, c k * f k (x k)‖
          ≤ ∑' k : ℕ, ‖c k * f k (x k)‖ := norm_tsum_le_tsum_norm (hsumm x).norm
        _ = ∑' k : ℕ, |c k * f k (x k)| := by simp only [Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, c k * ‖x‖ :=
            (hsumm x).abs.tsum_le_tsum (hterm x) (hc_summ.mul_right ‖x‖)
        _ = (∑' k : ℕ, c k) * ‖x‖ := tsum_mul_right

/-- Theorem 2.9: if a countable
$c_0$-direct sum $c_0(\mathbb{N}, X_n)$ of real Banach spaces satisfies the countable relatively
weakly open characterization of $\mathrm{SSD2P}$, then at least one factor $X_p$ fails to be
uniformly convex. -/
theorem c0_sum_not_uniformConvex_of_relWeaklyOpen_ssd2p
    {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    (h : ∀ (U : ℕ → Set (C0DirectSum ℝ X)) (ε : ℝ), 0 < ε →
      (∀ n, (U n).Nonempty ∧
        NormedSpace.IsRelWeaklyOpen (C0DirectSum ℝ X)
          (Metric.closedBall (0 : C0DirectSum ℝ X) 1) (U n)) →
      ∃ (x : ℕ → C0DirectSum ℝ X) (y : C0DirectSum ℝ X),
        (∀ n, x n ∈ U n) ∧
        y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 ∧
        1 - ε ≤ ‖y‖ ∧
        (∀ n, x n + y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 ∧
              x n - y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1)) :
    ∃ p : ℕ, ¬ UniformConvexSpace (X p) := by
  classical
  have hex_nt : ∃ p₀ : ℕ, Nontrivial (X p₀) := by
    obtain ⟨_, y, _, _, hy_norm, _⟩ :=
      h (fun _ ↦ Metric.closedBall (0 : C0DirectSum ℝ X) 1) (1 / 4) (by norm_num)
        (fun _ ↦ ⟨⟨0, by simp⟩, by simp⟩)
    by_contra hnone; push Not at hnone
    have : Subsingleton (X 0) := hnone 0
    have hy0 : y = 0 := by ext k; have := hnone k; exact Subsingleton.elim _ _
    rw [hy0, norm_zero] at hy_norm; linarith
  obtain ⟨p₀, hp₀⟩ := hex_nt
  let S_nt : Set ℕ := {k : ℕ | Nontrivial (X k)}
  have hφ_ex :
      ∃ φ : ℕ → ℕ, (∀ n, Nontrivial (X (φ n))) ∧ ∀ k, Nontrivial (X k) → k ∈ Set.range φ := by
    by_cases hinf : S_nt.Infinite
    · have : Infinite S_nt := hinf.to_subtype
      let _ : Denumerable S_nt := Denumerable.ofEncodableOfInfinite S_nt
      let e : ℕ ≃ S_nt := (Denumerable.eqv S_nt).symm
      exact ⟨fun n ↦ (e n).1, fun n ↦ (e n).2, fun k hk ↦
        ⟨e.symm ⟨k, hk⟩, congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)⟩⟩
    · have hfin : S_nt.Finite := Set.not_infinite.mp hinf
      let F : Finset ℕ := hfin.toFinset
      let e : Fin F.card ≃ F := (Finset.equivFin F).symm
      refine ⟨fun n ↦ if hn : n < F.card then (e ⟨n, hn⟩).1 else p₀, fun n ↦ ?_, fun k hk ↦ ?_⟩
      · dsimp only; split_ifs with hn
        · exact hfin.mem_toFinset.mp (e ⟨n, hn⟩).2
        · exact hp₀
      · have hkF : k ∈ F := hfin.mem_toFinset.mpr hk
        let idx : Fin F.card := e.symm ⟨k, hkF⟩
        refine ⟨idx.1, ?_⟩
        dsimp only; rw [dite_eq_left idx.2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hkF⟩)
  obtain ⟨φ, hφ_nt, hφ_surj⟩ := hφ_ex
  have hf_ex : ∀ k : ℕ, ∃ f : StrongDual ℝ (X k), ‖f‖ ≤ 1 ∧ (Nontrivial (X k) → ‖f‖ = 1) := by
    intro k
    by_cases hnt : Nontrivial (X k)
    · have := hnt
      obtain ⟨v, hv⟩ := exists_ne (0 : X k)
      obtain ⟨f, hf1, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
      exact ⟨f, hf1.le, fun _ ↦ hf1⟩
    · exact ⟨0, by simp, fun hnt' ↦ absurd hnt' hnt⟩
  choose f hf_le hf_nt using hf_ex
  let w (n k : ℕ) : ℝ :=
    if ¬ Nontrivial (X k) then 0
    else if k = φ n then (1 / 2 : ℝ)
    else (1 / 2 : ℝ) ^ (k + 2)
  have hw_nonneg : ∀ n k, 0 ≤ w n k := fun n k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_le_geom :
      ∀ n k, w n k ≤ (if k = φ n then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) ^ (k + 2) := by
    intro n k; dsimp [w]; split_ifs <;> norm_num; positivity
  have hw_summ : ∀ n, Summable (w n) := fun n ↦
    Summable.of_nonneg_of_le (hw_nonneg n) (hw_le_geom n)
      ((summable_of_ne_finset_zero (s := {φ n}) fun k hk ↦ by
        rw [ite_eq_right]; simpa using hk).add
        ((summable_geometric_two).comp_injective (fun _ _ h ↦ by omega)))
  have hw_diag : ∀ n, w n (φ n) = 1 / 2 := fun n ↦ by
    dsimp [w]; rw [ite_eq_right, ite_eq_left]; · rfl
    · exact not_not.mpr (hφ_nt n)
  let S (n : ℕ) : ℝ := ∑' k : ℕ, w n k
  have hS_ge : ∀ n, (1 / 2 : ℝ) ≤ S n := fun n ↦
    (hw_diag n).symm.trans_le ((hw_summ n).le_tsum (φ n) (fun k _ ↦ hw_nonneg n k))
  have hS_pos : ∀ n, 0 < S n := fun n ↦ by linarith [hS_ge n]
  let c (n k : ℕ) : ℝ := (S n)⁻¹ * w n k
  have hc_nonneg : ∀ n k, 0 ≤ c n k := fun n k ↦
    mul_nonneg (inv_nonneg.mpr (hS_pos n).le) (hw_nonneg n k)
  have hc_summ : ∀ n, Summable (c n) := fun n ↦ (hw_summ n).mul_left _
  have hc_tsum : ∀ n, ∑' k : ℕ, c n k = 1 := fun n ↦ by
    dsimp [c]; rw [tsum_mul_left, inv_mul_cancel₀ (hS_pos n).ne']
  have hc_diag_ge : ∀ n m, c n (φ m) ≤ c n (φ n) := fun n m ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hS_pos n).le)
    rw [hw_diag]
    dsimp [w]; split_ifs <;> norm_num
    have hpow : (1 / 2 : ℝ) ^ (φ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hrw : (1 / 2 : ℝ) ^ (φ m + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (φ m) := by rw [pow_add]; ring
    linarith
  have hc_pos : ∀ n m, 0 < c n (φ m) := fun n m ↦ by
    refine mul_pos (inv_pos.mpr (hS_pos n)) ?_
    dsimp [w]
    rw [ite_eq_right]
    · split_ifs <;> positivity
    · exact not_not.mpr (hφ_nt m)
  let xStar (n : ℕ) : StrongDual ℝ (C0DirectSum ℝ X) :=
    weightedC0Functional (c n) (hc_nonneg n) (hc_summ n) f hf_le
  let U (idx : ℕ) : Set (C0DirectSum ℝ X) :=
    let p := Nat.unpair idx
    {x ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 |
      1 - ((p.2 + 1 : ℝ)⁻¹) * c p.1 (φ p.2) < xStar p.1 x}
  have hU_prop : ∀ idx : ℕ, (U idx).Nonempty ∧
      NormedSpace.IsRelWeaklyOpen (C0DirectSum ℝ X)
        (Metric.closedBall (0 : C0DirectSum ℝ X) 1) (U idx) := by
    intro idx
    let n := (Nat.unpair idx).1
    let m := (Nat.unpair idx).2
    refine ⟨?_, ?_⟩
    · let δ : ℝ := ((m + 1 : ℝ)⁻¹) * c n (φ m)
      have hδ_pos : 0 < δ := mul_pos (by positivity) (hc_pos n m)
      have ht_sum : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, c n k) atTop (𝓝 1) := by
        rw [← hc_tsum n]
        exact (hc_summ n).hasSum.tendsto_sum_nat
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht_sum (δ / 4) (by linarith)
      have hK_gt : 1 - δ / 4 < ∑ k ∈ Finset.range K, c n k := by
        have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl)
        linarith
      let r0 : ℝ := max (1 - δ / 4) 0
      have hr0_lt : r0 < 1 := max_lt (by linarith) zero_lt_one
      choose v_nt hv_ball hv_eval using fun k : {k : ℕ // Nontrivial (X k)} ↦
        exists_ball_eval_gt (hf_nt k.1 k.2) hr0_lt
      let v (k : ℕ) : X k := if hk : Nontrivial (X k) then v_nt ⟨k, hk⟩ else 0
      have hv_norm : ∀ k, ‖v k‖ ≤ 1 := fun k ↦ by
        dsimp [v]; split_ifs with hk
        · simpa using hv_ball ⟨k, hk⟩
        · simp
      let x₀ : C0DirectSum ℝ X := ∑ k ∈ Finset.range K, C0DirectSum.single (𝕜 := ℝ) k (v k)
      refine ⟨x₀, mem_closedBall_zero_iff.mpr (norm_sum_c0Single_le fun k _ ↦ hv_norm k), ?_⟩
      have hx₀_coord : ∀ k, x₀ k = if k < K then v k else 0 := fun k ↦ by
        dsimp [x₀]
        rw [C0DirectSum.sum_apply]
        split_ifs with hk
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; exact C0DirectSum.single_eq_of_ne (Ne.symm hjk) (v j)
          · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
        · exact Finset.sum_eq_zero fun j hj ↦
            C0DirectSum.single_eq_of_ne (fun h : k = j ↦ hk (h ▸ Finset.mem_range.mp hj)) (v j)
      have htsum_fin : xStar n x₀ = ∑ k ∈ Finset.range K, c n k * f k (v k) := by
        change ∑' k : ℕ, c n k * f k (x₀ k) = _
        rw [tsum_eq_sum (s := Finset.range K)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hx₀_coord k, ite_eq_left]
          exact Finset.mem_range.mp hk
        · intro k hk
          rw [hx₀_coord k, ite_eq_right, map_zero, mul_zero]
          exact fun hlt ↦ hk (Finset.mem_range.mpr hlt)
      have hsum_ge : ∑ k ∈ Finset.range K, c n k * f k (v k) ≥
          (1 - δ / 4) * ∑ k ∈ Finset.range K, c n k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : Nontrivial (X k)
        · have hfk : 1 - δ / 4 ≤ f k (v k) := by
            dsimp [v]
            rw [dite_eq_left]
            · exact (le_max_left _ _).trans (hv_eval ⟨k, hk⟩).le
            · exact hk
          calc (1 - δ / 4) * c n k = c n k * (1 - δ / 4) := mul_comm _ _
            _ ≤ c n k * f k (v k) := mul_le_mul_of_nonneg_left hfk (hc_nonneg n k)
        · have hc0 : c n k = 0 := by
            dsimp [c, w]
            rw [ite_eq_left, mul_zero]
            exact hk
          simp [hc0]
      have hc_le1 : c n (φ m) ≤ 1 :=
        ((hc_summ n).le_tsum (φ m) fun k _ ↦ hc_nonneg n k).trans_eq (hc_tsum n)
      have hinv_le1 : ((m + 1 : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      have hδ_le1 : δ ≤ 1 :=
        (mul_le_mul hinv_le1 hc_le1 (hc_nonneg n _) zero_le_one).trans_eq (mul_one 1)
      have h1d : 1 - δ / 4 ≤ 1 := by linarith
      have hprod_ge : (1 - δ / 4) * (1 - δ / 4) ≤
          (1 - δ / 4) * ∑ k ∈ Finset.range K, c n k :=
        mul_le_mul_of_nonneg_left hK_gt.le (by linarith)
      have hquad : 1 - δ < (1 - δ / 4) * (1 - δ / 4) := by nlinarith [sq_nonneg δ]
      change 1 - δ < xStar n x₀
      linarith
    · have hset : U idx = {x ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 |
          ∀ _ : Unit, 1 - ((m + 1 : ℝ)⁻¹) * c n (φ m) < xStar n x} := by ext; simp [U, n, m]
      rw [hset]
      exact NormedSpace.isRelWeaklyOpen_closedBall_gt
        (fun _ : Unit ↦ xStar n) (fun _ : Unit ↦ 1 - ((m + 1 : ℝ)⁻¹) * c n (φ m))
  obtain ⟨x, y, hx_mem, hy_ball, hy_norm, hxy_ball⟩ := h U (1 / 4) (by norm_num) hU_prop
  have hex_p : ∃ p : ℕ, 1 / 2 ≤ ‖y p‖ := by
    by_contra hnone
    push Not at hnone
    have hy_le : ‖y‖ ≤ 1 / 2 :=
      (C0DirectSum.norm_le_iff (by norm_num)).2 fun k ↦ (hnone k).le
    linarith
  obtain ⟨p, hp_norm⟩ := hex_p
  have hp_nt : Nontrivial (X p) := by
    rw [nontrivial_iff]
    refine ⟨y p, 0, fun h0 ↦ ?_⟩
    rw [h0, norm_zero] at hp_norm
    linarith
  obtain ⟨n₀, hn₀⟩ := hφ_surj p hp_nt
  have hx_coord_ge : ∀ m : ℕ, 1 - ((m + 1 : ℝ)⁻¹) ≤ ‖(x (Nat.pair n₀ m)) p‖ := by
    intro m
    let xm := x (Nat.pair n₀ m)
    have hxm_mem : 1 - ((m + 1 : ℝ)⁻¹) * c n₀ (φ m) < xStar n₀ xm := by
      have hm := (hx_mem (Nat.pair n₀ m)).2
      simpa [U, Nat.unpair_pair] using hm
    have hxm_ball : ‖xm‖ ≤ 1 := by simpa using (hx_mem (Nat.pair n₀ m)).1
    have hfk_le1 : ∀ k : ℕ, |f k (xm k)| ≤ 1 := fun k ↦ by
      rw [← Real.norm_eq_abs]
      exact ((f k).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (hf_le k) (norm_nonneg _)).trans
          (by rw [one_mul]; exact (C0DirectSum.norm_apply_le_norm xm k).trans hxm_ball))
    have hsumm_term : Summable (fun k : ℕ ↦ c n₀ k * f k (xm k)) :=
      Summable.of_norm_bounded ((hc_summ n₀).mul_right 1) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg n₀ k), mul_one]
        exact mul_le_of_le_one_right (hc_nonneg n₀ k) (hfk_le1 k)
    have hsplit : xStar n₀ xm =
        c n₀ p * f p (xm p) + ∑' k : ℕ, (if k = p then 0 else c n₀ k * f k (xm k)) :=
      hsumm_term.tsum_eq_add_tsum_ite p
    have hrest_summ : Summable (fun k : ℕ ↦ if k = p then (0 : ℝ) else c n₀ k) :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hc_nonneg n₀ k])
        (fun k ↦ by split_ifs <;> simp [hc_nonneg n₀ k]) (hc_summ n₀)
    have hrest_le : (∑' k : ℕ, (if k = p then 0 else c n₀ k * f k (xm k))) ≤ 1 - c n₀ p := by
      have hterm_le : ∀ k : ℕ, (if k = p then 0 else c n₀ k * f k (xm k)) ≤
          (if k = p then 0 else c n₀ k) := fun k ↦ by
        split_ifs with hkp
        · exact le_rfl
        · exact mul_le_of_le_one_right (hc_nonneg n₀ k) ((le_abs_self _).trans (hfk_le1 k))
      have hrest_term_summ :
          Summable (fun k : ℕ ↦ if k = p then (0 : ℝ) else c n₀ k * f k (xm k)) :=
        Summable.of_norm_bounded hrest_summ fun k ↦ by
          split_ifs with hkp
          · simp
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg n₀ k)]
            exact mul_le_of_le_one_right (hc_nonneg n₀ k) (hfk_le1 k)
      have hsum_rest : (∑' k : ℕ, (if k = p then (0 : ℝ) else c n₀ k)) = 1 - c n₀ p := by
        have h1 := (hc_summ n₀).tsum_eq_add_tsum_ite p
        rw [hc_tsum n₀] at h1
        linarith
      exact (hrest_term_summ.tsum_le_tsum hterm_le hrest_summ).trans_eq hsum_rest
    have hfp_le : f p (xm p) ≤ ‖xm p‖ :=
      (Real.le_norm_self _).trans (((f p).le_opNorm _).trans
        (by rw [hf_nt p hp_nt, one_mul]))
    have hc_p_pos : 0 < c n₀ p := hn₀ ▸ hc_pos n₀ n₀
    have hc_m_le : c n₀ (φ m) ≤ c n₀ p := hn₀ ▸ hc_diag_ge n₀ m
    have hprod_le : ((m + 1 : ℝ)⁻¹) * c n₀ (φ m) ≤ ((m + 1 : ℝ)⁻¹) * c n₀ p :=
      mul_le_mul_of_nonneg_left hc_m_le (by positivity)
    have hmul_ineq : c n₀ p * (1 - ((m + 1 : ℝ)⁻¹)) < c n₀ p * ‖xm p‖ := by
      rw [hsplit] at hxm_mem
      have h1 : c n₀ p - ((m + 1 : ℝ)⁻¹) * c n₀ p < c n₀ p * f p (xm p) := by linarith
      have h2 : c n₀ p * f p (xm p) ≤ c n₀ p * ‖xm p‖ :=
        mul_le_mul_of_nonneg_left hfp_le hc_p_pos.le
      have h3 : c n₀ p * (1 - ((m + 1 : ℝ)⁻¹)) = c n₀ p - ((m + 1 : ℝ)⁻¹) * c n₀ p := by ring
      linarith
    exact (lt_of_mul_lt_mul_left hmul_ineq hc_p_pos.le).le
  by_contra hall
  push Not at hall
  have huc : UniformConvexSpace (X p) := hall p
  obtain ⟨δ, hδ_pos, huc_bound⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub (X p) (ε := 1) zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  let xm := x (Nat.pair n₀ m)
  have hadd_ball : ‖xm p + y p‖ ≤ 1 := by
    have hb : ‖xm + y‖ ≤ 1 := by simpa using (hxy_ball (Nat.pair n₀ m)).1
    exact (C0DirectSum.norm_apply_le_norm (xm + y) p).trans hb
  have hsub_ball : ‖xm p - y p‖ ≤ 1 := by
    have hb : ‖xm - y‖ ≤ 1 := by simpa using (hxy_ball (Nat.pair n₀ m)).2
    exact (C0DirectSum.norm_apply_le_norm (xm - y) p).trans hb
  have hdist_ge : (1 : ℝ) ≤ dist (xm p + y p) (xm p - y p) := by
    rw [dist_eq_norm]
    have heq : (xm p + y p) - (xm p - y p) = (2 : ℝ) • y p := by rw [two_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [dist_eq_norm] at hdist_ge
  have hmid_le : ‖(xm p + y p) + (xm p - y p)‖ ≤ 2 - δ :=
    huc_bound hadd_ball hsub_ball hdist_ge
  have hmid_eq : (xm p + y p) + (xm p - y p) = (2 : ℝ) • xm p := by rw [two_smul]; abel
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_le
  have hxm_ge := hx_coord_ge m
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hinv_lt : ((m + 1 : ℝ)⁻¹) < δ / 2 := by
    rw [inv_lt_comm₀ hm_pos (half_pos hδ_pos)]
    have hdiv : 2 / δ = (δ / 2)⁻¹ := by field_simp
    linarith
  linarith

end TheoremC0UniformConvex

/-! ### Remark 2.5, Example 2.10 & Proposition 2.11 -/

section RemarkAndProposition

private lemma uniformConvexSpace_lp {α : Type u} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal) :
    UniformConvexSpace (lp (fun _ : α ↦ ℝ) p) := by
  exact
    { uniform_convex := fun {ε} hε ↦ by
        let q : ℝ := p.toReal
        have hq0 : 0 < q := by linarith
        obtain ⟨δ₂, hδ₂, hcomb₂⟩ :=
          TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := ℝ) hp1
            (η := ε ^ q / 4) (by positivity)
        have h2q : (2 : ℝ) ^ (q - 1) * 2 = 2 ^ q := by
          have : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (q - 1 + 1) :=
            (Real.rpow_add zero_lt_two _ _).symm
          simpa using this
        let B : ℝ := max 0 ((2 ^ (q - 1) + δ₂ * (ε ^ q / 4)) * 2 - δ₂ * ε ^ q)
        have hB_lt : B < 2 ^ q := by
          have h1 : (2 ^ (q - 1) + δ₂ * (ε ^ q / 4)) * 2 - δ₂ * ε ^ q < 2 ^ q := by
            have hpos : 0 < δ₂ * (ε ^ q / 2) := by positivity
            linarith
          exact max_lt (by positivity) h1
        let r : ℝ := B ^ q⁻¹
        have hr_lt : r < 2 := by
          have h1 : B ^ q⁻¹ < (2 ^ q) ^ q⁻¹ :=
            Real.rpow_lt_rpow (le_max_left _ _) hB_lt (inv_pos.mpr hq0)
          rwa [Real.rpow_rpow_inv zero_le_two hq0.ne'] at h1
        refine ⟨2 - r, by linarith, fun x hx y hy hxy ↦ ?_⟩
        have hx_norm : ‖x‖ = 1 := hx
        have hy_norm : ‖y‖ = 1 := hy
        have hsum_x : Summable (fun i : α ↦ ‖x i‖ ^ q) := (lp.hasSum_norm hq0 x).summable
        have hsum_y : Summable (fun i : α ↦ ‖y i‖ ^ q) := (lp.hasSum_norm hq0 y).summable
        have hsum_add : Summable (fun i : α ↦ ‖x i + y i‖ ^ q) :=
          (lp.hasSum_norm hq0 (x + y)).summable
        have hsum_sub : Summable (fun i : α ↦ ‖x i - y i‖ ^ q) :=
          (lp.hasSum_norm hq0 (x - y)).summable
        have hsum_xy : Summable (fun i : α ↦ ‖x i‖ ^ q + ‖y i‖ ^ q) := hsum_x.add hsum_y
        have hpt₂ : ∀ i : α,
            ‖x i + y i‖ ^ q + δ₂ * ‖x i - y i‖ ^ q ≤
              (2 ^ (q - 1) + δ₂ * (ε ^ q / 4)) * (‖x i‖ ^ q + ‖y i‖ ^ q) :=
          fun i ↦ hcomb₂ (x i) (y i)
        have htsum_ineq₂ : ‖x + y‖ ^ q + δ₂ * ‖x - y‖ ^ q ≤
            (2 ^ (q - 1) + δ₂ * (ε ^ q / 4)) * 2 := by
          have h := (hsum_add.add (hsum_sub.mul_left δ₂)).tsum_le_tsum hpt₂ (hsum_xy.mul_left _)
          have hadd_eq : (∑' i : α, ‖x i + y i‖ ^ q) = ‖x + y‖ ^ q := by
            have h1 := (lp.norm_rpow_eq_tsum hq0 (x + y)).symm
            simpa only [lp.coeFn_add, Pi.add_apply] using h1
          have hsub_eq : (∑' i : α, ‖x i - y i‖ ^ q) = ‖x - y‖ ^ q := by
            have h1 := (lp.norm_rpow_eq_tsum hq0 (x - y)).symm
            simpa only [lp.coeFn_sub, Pi.sub_apply] using h1
          rw [hsum_add.tsum_add (hsum_sub.mul_left δ₂), tsum_mul_left, tsum_mul_left,
            hsum_x.tsum_add hsum_y, hadd_eq, hsub_eq,
            ← lp.norm_rpow_eq_tsum hq0 x, ← lp.norm_rpow_eq_tsum hq0 y,
            hx_norm, hy_norm, Real.one_rpow, one_add_one_eq_two] at h
          exact h
        have hxy_pow : ε ^ q ≤ ‖x - y‖ ^ q := Real.rpow_le_rpow hε.le hxy hq0.le
        have hnorm_pow_le : ‖x + y‖ ^ q ≤ B := by
          have h1 : ‖x + y‖ ^ q ≤ (2 ^ (q - 1) + δ₂ * (ε ^ q / 4)) * 2 - δ₂ * ε ^ q := by
            nlinarith [mul_le_mul_of_nonneg_left hxy_pow hδ₂.le]
          exact h1.trans (le_max_right _ _)
        have hnorm_le : ‖x + y‖ ≤ r := by
          calc ‖x + y‖ = (‖x + y‖ ^ q) ^ q⁻¹ :=
                (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
            _ ≤ B ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hnorm_pow_le (inv_nonneg.mpr hq0.le)
        linarith }

private lemma lp_infty_summable_abs_eval_single {α : Type u} [DecidableEq α]
    (φ : StrongDual ℝ (lp (fun _ : α ↦ ℝ) ∞)) :
    Summable (fun i : α ↦ |φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)|) := by
  refine summable_of_sum_le (c := ‖φ‖) (fun _ ↦ abs_nonneg _) fun F ↦ ?_
  let sgn (i : α) : ℝ := if 0 ≤ φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) then 1 else -1
  let v : lp (fun _ : α ↦ ℝ) ∞ := ∑ i ∈ F, lp.single (E := fun _ : α ↦ ℝ) ∞ i (sgn i)
  have hv_norm : ‖v‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    dsimp [v]
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k]
      · simp only [lp.single_apply, sgn]
        split_ifs <;> norm_num
      · intro i _ hik; simp [hik]
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero fun i hi ↦ by
          have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
          exact lp.single_apply_ne (E := fun _ : α ↦ ℝ) _ _ _ hik.symm]
      norm_num
  have hsum_eq : ∑ i ∈ F, |φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)| = φ v := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : lp.single (E := fun _ : α ↦ ℝ) ∞ i (sgn i) =
        sgn i • lp.single (E := fun _ : α ↦ ℝ) ∞ i 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul]
    dsimp [sgn]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
  rw [hsum_eq]
  exact (Real.le_norm_self _).trans ((φ.le_opNorm v).trans
    (by simpa using mul_le_mul_of_nonneg_left hv_norm (norm_nonneg φ)))

/-- Example 2.10: when `#α = κ` (`κ > ℵ₀`),
$\ell_\infty(\alpha)$ satisfies the net characterization on its entire unit sphere (hence for every
subset of cardinality `< 2^κ`). -/
theorem example_lp_infty_net_characterization {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) (A : Set (lp (fun _ : α ↦ ℝ) ∞))
    (hA : A ⊆ Metric.sphere (0 : lp (fun _ : α ↦ ℝ) ∞) 1) :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (y : A → ι → lp (fun _ : α ↦ ℝ) ∞) (z : ι → lp (fun _ : α ↦ ℝ) ∞),
      (∀ x : A, ∀ s : ι, y x s ∈ Metric.sphere (0 : lp (fun _ : α ↦ ℝ) ∞) 1) ∧
      (∀ s : ι, z s ∈ Metric.sphere (0 : lp (fun _ : α ↦ ℝ) ∞) 1) ∧
      (∀ x : A, Filter.Tendsto (fun s : ι ↦ ‖y x s + z s‖) Filter.atTop (𝓝 1) ∧
                Filter.Tendsto (fun s : ι ↦ ‖y x s - z s‖) Filter.atTop (𝓝 1)) ∧
      Filter.Tendsto (fun s : ι ↦ toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) (z s))
        Filter.atTop (𝓝 0) ∧
      (∀ x : A, Filter.Tendsto (fun s : ι ↦ toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) (y x s))
        Filter.atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) x.1))) := by
  classical
  have hinf : Infinite α := Cardinal.infinite_iff.mpr (hα ▸ hκ.le)
  have hex_pair : ∀ s : Finset α, ∃ p : α × α, p.1 ∉ s ∧ p.2 ∉ s ∧ p.1 ≠ p.2 := by
    intro s
    obtain ⟨μ₁, hμ₁⟩ := Infinite.exists_notMem_finset s
    obtain ⟨μ₂, hμ₂⟩ := Infinite.exists_notMem_finset (insert μ₁ s)
    rw [Finset.mem_insert, not_or] at hμ₂
    exact ⟨(μ₁, μ₂), hμ₁, hμ₂.2, Ne.symm hμ₂.1⟩
  choose μpair hμ₁ hμ₂ hμ_ne using hex_pair
  let E := lp (fun _ : α ↦ ℝ) ∞
  let z (s : Finset α) : E := lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 1
  let y (x : A) (s : Finset α) : E :=
    x.1 - lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 (x.1 (μpair s).1) +
      lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).2 (1 - x.1 (μpair s).2)
  have hz_sph : ∀ s : Finset α, z s ∈ Metric.sphere (0 : E) 1 := fun s ↦ by
    rw [mem_sphere_zero_iff_norm]; dsimp [z]; rw [lp.norm_single (by norm_num), norm_one]
  have hy_sph : ∀ x : A, ∀ s : Finset α, y x s ∈ Metric.sphere (0 : E) 1 := by
    intro x s
    rw [mem_sphere_zero_iff_norm]
    have hx1 : ‖x.1‖ = 1 := by simpa using hA x.2
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      dsimp [y]
      by_cases hk1 : k = (μpair s).1
      · subst hk1
        have hne : (μpair s).1 ≠ (μpair s).2 := hμ_ne s
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
      · by_cases hk2 : k = (μpair s).2
        · subst hk2
          have hne : (μpair s).2 ≠ (μpair s).1 := (hμ_ne s).symm
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        · simp only [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2, sub_zero, add_zero]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k).trans hx1.le
    · calc (1 : ℝ) = ‖(y x s) (μpair s).2‖ := by
            have hne : (μpair s).2 ≠ (μpair s).1 := (hμ_ne s).symm
            dsimp [y]
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        _ ≤ ‖y x s‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (y x s) (μpair s).2
  have hyz_norm : ∀ (x : A) (s : Finset α) (sgn : ℝ), |sgn| = 1 → ‖y x s + sgn • z s‖ = 1 := by
    intro x s sgn hsgn
    have hx1 : ‖x.1‖ = 1 := by simpa using hA x.2
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [y, z]
      by_cases hk1 : k = (μpair s).1
      · subst hk1
        have hne : (μpair s).1 ≠ (μpair s).2 := hμ_ne s
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, hsgn]
      · by_cases hk2 : k = (μpair s).2
        · subst hk2
          have hne : (μpair s).2 ≠ (μpair s).1 := (hμ_ne s).symm
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        · simp only [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2, sub_zero, add_zero, mul_zero]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k).trans hx1.le
    · calc (1 : ℝ) = ‖(y x s + sgn • z s) (μpair s).2‖ := by
            have hne : (μpair s).2 ≠ (μpair s).1 := (hμ_ne s).symm
            rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp [y, z]
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
        _ ≤ ‖y x s + sgn • z s‖ :=
            lp.norm_apply_le_norm ENNReal.top_ne_zero (y x s + sgn • z s) (μpair s).2
  have hsingle_weak : Tendsto (fun i : α ↦
      toWeakSpace ℝ E (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)) cofinite (𝓝 0) := by
    rw [_root_.tendsto_nhds]
    intro W hW h0W
    obtain ⟨m, g, δ, _, hδ_pos, hg_mem⟩ := weakSpace_zero_nhds_basis hW h0W
    have hfin_each : ∀ j : Fin m,
        {i : α | δ ≤ |g j (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)|}.Finite := fun j ↦ by
      have hev := (lp_infty_summable_abs_eval_single (g j)).tendsto_cofinite_zero
        (Iio_mem_nhds hδ_pos)
      rw [Filter.mem_map, Filter.mem_cofinite] at hev
      exact hev.subset fun i hi ↦ by simpa [not_lt] using hi
    have hfin_union :
        (⋃ j : Fin m, {i : α | δ ≤ |g j (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)|}).Finite :=
      Set.finite_iUnion hfin_each
    rw [Filter.mem_cofinite]
    refine hfin_union.subset fun i hi ↦ ?_
    simp only [mem_compl_iff, mem_preimage] at hi
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    exact hi (hg_mem _ hnot)
  have hsingle_pair (idx : Finset α → α) (hidx : ∀ s, idx s ∉ s) : Tendsto (fun s : Finset α ↦
      toWeakSpace ℝ E (lp.single (E := fun _ : α ↦ ℝ) ∞ (idx s) 1)) atTop (𝓝 0) := by
    refine hsingle_weak.comp ?_
    rw [Filter.tendsto_def]
    intro S hS
    rw [Filter.mem_cofinite] at hS
    rw [Filter.mem_atTop_sets]
    refine ⟨hS.toFinset, fun s hs ↦ ?_⟩
    by_contra hnot
    exact hidx s (hs (hS.mem_toFinset.mpr hnot))
  have hsingle_pair1 := hsingle_pair (fun s ↦ (μpair s).1) hμ₁
  have hsingle_pair2 := hsingle_pair (fun s ↦ (μpair s).2) hμ₂
  refine ⟨Finset α, inferInstance, inferInstance, inferInstance, y, z, hy_sph, hz_sph,
    fun x ↦ ⟨?_, ?_⟩, hsingle_pair1, fun x ↦ ?_⟩
  · have h1 : ∀ s : Finset α, ‖y x s + z s‖ = 1 := fun s ↦ by
      simpa using hyz_norm x s 1 (by norm_num)
    simp_rw [h1]; exact tendsto_const_nhds
  · have h1 : ∀ s : Finset α, ‖y x s - z s‖ = 1 := fun s ↦ by
      simpa [sub_eq_add_neg, neg_one_smul] using hyz_norm x s (-1) (by norm_num)
    simp_rw [h1]; exact tendsto_const_nhds
  · rw [_root_.tendsto_nhds]
    intro W hW hxW
    let W' : Set (WeakSpace ℝ E) := (fun w ↦ w + toWeakSpace ℝ E x.1) ⁻¹' W
    have hW' : IsOpen W' := hW.preimage (continuous_id.add continuous_const)
    have h0W' : (0 : WeakSpace ℝ E) ∈ W' := by simpa [W'] using hxW
    obtain ⟨m, g, δ, _, hδ_pos, hg_mem⟩ := weakSpace_zero_nhds_basis hW' h0W'
    have hcomp_ev (idx : Finset α → α)
        (hlim_idx : Tendsto (fun s : Finset α ↦
          toWeakSpace ℝ E (lp.single (E := fun _ : α ↦ ℝ) ∞ (idx s) 1)) atTop (𝓝 0)) :
        ∀ᶠ s : Finset α in atTop, ∀ j : Fin m,
          |g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (idx s) 1)| < δ / 4 := by
      rw [eventually_all]
      intro j
      have hcont : Continuous (fun w : WeakSpace ℝ E ↦ g j ((toWeakSpace ℝ E).symm w)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ E).flip (g j)
      have hlim := (hcont.tendsto 0).comp hlim_idx
      simpa [Function.comp_def, Real.dist_eq] using
        Metric.tendsto_nhds.mp hlim (δ / 4) (by linarith)
    filter_upwards [hcomp_ev _ hsingle_pair1, hcomp_ev _ hsingle_pair2] with s hs1 hs2
    have hx1 : ‖x.1‖ = 1 := by simpa using hA x.2
    have hdiff_eq : y x s - x.1 =
        (-x.1 (μpair s).1) • lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 1 +
        (1 - x.1 (μpair s).2) • lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).2 1 := by
      dsimp [y]
      rw [← lp.single_smul, ← lp.single_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        lp.single_neg]
      abel
    have hmem' : toWeakSpace ℝ E (y x s - x.1) ∈ W' := by
      refine hg_mem (y x s - x.1) fun j ↦ ?_
      rw [hdiff_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hc1 : |-x.1 (μpair s).1| ≤ 1 := by
        rw [abs_neg, ← Real.norm_eq_abs]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 (μpair s).1).trans hx1.le
      have hc2 : |1 - x.1 (μpair s).2| ≤ 2 := by
        have h2 : |x.1 (μpair s).2| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 (μpair s).2).trans hx1.le
        have habs := abs_sub (1 : ℝ) (x.1 (μpair s).2)
        rw [abs_one] at habs
        linarith
      calc |(-x.1 (μpair s).1) * g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 1) +
            (1 - x.1 (μpair s).2) * g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).2 1)|
          ≤ |(-x.1 (μpair s).1) * g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 1)| +
            |(1 - x.1 (μpair s).2) * g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).2 1)| :=
              abs_add_le _ _
        _ = |-x.1 (μpair s).1| * |g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).1 1)| +
            |1 - x.1 (μpair s).2| * |g j (lp.single (E := fun _ : α ↦ ℝ) ∞ (μpair s).2 1)| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 * (δ / 4) + 2 * (δ / 4) := add_le_add
              (mul_le_mul hc1 (hs1 j).le (abs_nonneg _) zero_le_one)
              (mul_le_mul hc2 (hs2 j).le (abs_nonneg _) (by norm_num))
        _ < δ := by linarith
    simpa [W', map_sub, sub_add_cancel] using hmem'

/-- Proposition 2.11, `(i) → (ii)`:
if $X$ has $\mathrm{1\text{-}ASSD2P}_\kappa$ for $\kappa > \aleph_0$, then for every family
$\mathscr{U}$ of cardinality $< \kappa$ of nonempty relatively weakly open subsets of $B_X$ and
every relatively weakly open neighborhood $V$ of $0$ in $B_X$, there exist $x_U \in U$ and
$y \in V \cap S_X$ with $x_U \pm y \in B_X$. -/
theorem hasTransfiniteASSD2P_imp_relWeaklyOpen {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hX : HasTransfiniteASSD2P X κ)
    (𝒰 : Set (Set X)) (h𝒰_card : #𝒰 < κ)
    (h𝒰_open : ∀ U ∈ 𝒰, U.Nonempty ∧ NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) U)
    (V : Set X) (h0V : (0 : X) ∈ V)
    (hV_open : NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) V) :
    ∃ (x : 𝒰 → X) (y : X),
      (∀ U : 𝒰, x U ∈ U.1) ∧
      y ∈ V ∩ Metric.sphere (0 : X) 1 ∧
      (∀ U : 𝒰, x U + y ∈ Metric.closedBall (0 : X) 1 ∧ x U - y ∈ Metric.closedBall (0 : X) 1) := by
  classical
  have : Nontrivial X := by
    obtain ⟨_, y, _, _, hy, _⟩ := hX ∅ (empty_subset _) (by simp [pos_of_gt hκ])
    exact ⟨⟨y, 0, fun h0 ↦ by simp [h0] at hy⟩⟩
  choose m hm_pos xStar r δ hxStar_norm hδ_pos hr_pos hr_sum hslice using
    fun U : 𝒰 ↦ NormedSpace.bourgain_slice_lt (h𝒰_open U.1 U.2).1 (h𝒰_open U.1 U.2).2
  obtain ⟨_, W_weak, hW_open, hV_eq⟩ := hV_open
  have h0W : (0 : WeakSpace ℝ X) ∈ W_weak := by
    have hmem : (0 : X) ∈ Metric.closedBall (0 : X) 1 ∩ toWeakSpace ℝ X ⁻¹' W_weak := by
      rwa [← hV_eq]
    exact hmem.2
  obtain ⟨mV, gV, δV, hgV_norm, hδV_pos, hgV_mem⟩ := weakSpace_zero_nhds_basis hW_open h0W
  let A_𝒰 : Set (StrongDual ℝ X) := {f | ∃ (U : 𝒰) (j : Fin (m U)), f = xStar U j}
  let A_V : Set (StrongDual ℝ X) := Set.range gV
  let A : Set (StrongDual ℝ X) := A_𝒰 ∪ A_V
  have hA_sph : A ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 := by
    rintro f (⟨U, j, rfl⟩ | ⟨j, rfl⟩)
    · rw [mem_sphere_zero_iff_norm]; exact hxStar_norm U j
    · rw [mem_sphere_zero_iff_norm]; exact hgV_norm j
  have hA_𝒰_card : #A_𝒰 < κ := by
    have hsurj : #A_𝒰 ≤ #(Σ U : 𝒰, Fin (m U)) :=
      Cardinal.mk_le_of_surjective (f := fun p : Σ U : 𝒰, Fin (m U) ↦
        (⟨xStar p.1 p.2, p.1, p.2, rfl⟩ : A_𝒰)) fun ⟨_, U, j, h⟩ ↦ ⟨⟨U, j⟩, Subtype.ext h.symm⟩
    have hsig : #(Σ U : 𝒰, Fin (m U)) ≤ #𝒰 * ℵ₀ := by
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun U : 𝒰 ↦ #(Fin (m U)))
          ≤ Cardinal.sum (fun _ : 𝒰 ↦ ℵ₀) :=
            Cardinal.sum_le_sum _ _ fun U ↦ by simp
        _ = #𝒰 * ℵ₀ := by simp [Cardinal.sum_const, mul_comm]
    exact hsurj.trans_lt (hsig.trans_lt (Cardinal.mul_lt_of_lt hκ.le h𝒰_card hκ))
  have hA_V_card : #A_V < κ :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_range gV)).trans hκ
  have hA_card : #A < κ :=
    (Cardinal.mk_union_le A_𝒰 A_V).trans_lt (Cardinal.add_lt_of_lt hκ.le hA_𝒰_card hA_V_card)
  obtain ⟨B, y, hB_sph, hB_norms, hy_sph, hBy_sph⟩ := hX A hA_sph hA_card
  have hw_ex : ∀ (U : 𝒰) (j : Fin (m U)), ∃ w ∈ B, 1 - δ U < xStar U j w := by
    intro U j
    let r0 : ℝ := max (1 - δ U / 2) (1 / 2)
    have hr0_mem : r0 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (by linarith [hδ_pos U]) (by norm_num)⟩
    obtain ⟨w, hwB, hw_ge⟩ := hB_norms r0 hr0_mem (xStar U j) (Or.inl ⟨U, j, rfl⟩)
    refine ⟨w, hwB, ?_⟩
    have hlt : 1 - δ U < r0 :=
      (by linarith [hδ_pos U] : 1 - δ U < 1 - δ U / 2).trans_le (le_max_left _ _)
    exact hlt.trans_le hw_ge
  choose w hw_B hw_eval using hw_ex
  have hwV_ex : ∀ j : Fin mV, ∃ w ∈ B, 1 - δV < gV j w := by
    intro j
    let r0 : ℝ := max (1 - δV / 2) (1 / 2)
    have hr0_mem : r0 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (by linarith) (by norm_num)⟩
    obtain ⟨w, hwB, hw_ge⟩ := hB_norms r0 hr0_mem (gV j) (Or.inr ⟨j, rfl⟩)
    refine ⟨w, hwB, ?_⟩
    have hlt : 1 - δV < r0 := (by linarith : 1 - δV < 1 - δV / 2).trans_le (le_max_left _ _)
    exact hlt.trans_le hw_ge
  choose wV hwV_B hwV_eval using hwV_ex
  let x : 𝒰 → X := fun U ↦ ∑ j : Fin (m U), r U j • w U j
  refine ⟨x, y, fun U ↦ hslice U (fun j ↦ w U j) (fun j ↦ ?_), ⟨?_, hy_sph⟩, fun U ↦ ?_⟩
  · refine ⟨mem_closedBall_zero_iff.mpr (le_of_eq (by simpa using hB_sph (hw_B U j))), hw_eval U j⟩
  · rw [hV_eq]
    refine ⟨mem_closedBall_zero_iff.mpr (le_of_eq (by simpa using hy_sph)), hgV_mem y fun j ↦ ?_⟩
    have hadd1 : gV j (wV j) + gV j y ≤ 1 := by
      have hb : ‖wV j + y‖ = 1 := by simpa using (hBy_sph (wV j) (hwV_B j)).1
      calc gV j (wV j) + gV j y = gV j (wV j + y) := (map_add _ _ _).symm
        _ ≤ ‖gV j (wV j + y)‖ := Real.le_norm_self _
        _ ≤ ‖gV j‖ * ‖wV j + y‖ := (gV j).le_opNorm _
        _ = 1 := by rw [hgV_norm j, hb, mul_one]
    have hsub1 : gV j (wV j) - gV j y ≤ 1 := by
      have hb : ‖wV j - y‖ = 1 := by simpa using (hBy_sph (wV j) (hwV_B j)).2
      calc gV j (wV j) - gV j y = gV j (wV j - y) := (map_sub _ _ _).symm
        _ ≤ ‖gV j (wV j - y)‖ := Real.le_norm_self _
        _ ≤ ‖gV j‖ * ‖wV j - y‖ := (gV j).le_opNorm _
        _ = 1 := by rw [hgV_norm j, hb, mul_one]
    rw [abs_lt]
    have hgj := hwV_eval j
    refine ⟨?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsum : x U + y = ∑ j : Fin (m U), r U j • (w U j + y) := by
        simp only [x, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hr_sum U, one_smul]
      rw [hsum]
      calc ‖∑ j : Fin (m U), r U j • (w U j + y)‖
          ≤ ∑ j : Fin (m U), ‖r U j • (w U j + y)‖ := norm_sum_le _ _
        _ = ∑ j : Fin (m U), r U j * ‖w U j + y‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hr_pos U j).le]
        _ = ∑ j : Fin (m U), r U j * 1 := Finset.sum_congr rfl fun j _ ↦ by
            have hb : ‖w U j + y‖ = 1 := by simpa using (hBy_sph (w U j) (hw_B U j)).1
            rw [hb]
        _ = 1 := by simp [hr_sum U]
    · rw [mem_closedBall_zero_iff]
      have hsub : x U - y = ∑ j : Fin (m U), r U j • (w U j - y) := by
        simp only [x, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hr_sum U, one_smul]
      rw [hsub]
      calc ‖∑ j : Fin (m U), r U j • (w U j - y)‖
          ≤ ∑ j : Fin (m U), ‖r U j • (w U j - y)‖ := norm_sum_le _ _
        _ = ∑ j : Fin (m U), r U j * ‖w U j - y‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hr_pos U j).le]
        _ = ∑ j : Fin (m U), r U j * 1 := Finset.sum_congr rfl fun j _ ↦ by
            have hb : ‖w U j - y‖ = 1 := by simpa using (hBy_sph (w U j) (hw_B U j)).2
            rw [hb]
        _ = 1 := by simp [hr_sum U]

/-- Remark 2.5 and Section 2.3 opening
(`\label{subsection: some more remarks}`, line 295): for `κ > ℵ₀` and `#α = κ`, the
$c_0$-direct sum $c_0(\mathbb{N}, \ell_{n+2}(\alpha))$ enjoys $\mathrm{SSD2P}_\kappa$, fails
the countable relatively weakly open characterization of $\mathrm{SSD2P}$, and consequently
fails $\mathrm{1\text{-}ASSD2P}_\kappa$. -/
theorem example_c0_sum_lp_not_hasTransfiniteASSD2P {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    HasTransfiniteSSD2P
      (C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞))) κ ∧
    ¬ (∀ (U : ℕ →
          Set (C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)))) (ε : ℝ),
        0 < ε →
        (∀ n, (U n).Nonempty ∧
          NormedSpace.IsRelWeaklyOpen
            (C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)))
            (Metric.closedBall 0 1) (U n)) →
        ∃ (x : ℕ → C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)))
          (y : C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞))),
          (∀ n, x n ∈ U n) ∧
          y ∈ Metric.closedBall 0 1 ∧
          1 - ε ≤ ‖y‖ ∧
          (∀ n, x n + y ∈ Metric.closedBall 0 1 ∧ x n - y ∈ Metric.closedBall 0 1)) ∧
    ¬ HasTransfiniteASSD2P
      (C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞))) κ := by
  let E := C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞))
  have hrel :
      ¬ (∀ (U : ℕ → Set E) (ε : ℝ), 0 < ε →
          (∀ n, (U n).Nonempty ∧
            NormedSpace.IsRelWeaklyOpen E (Metric.closedBall 0 1) (U n)) →
          ∃ (x : ℕ → E) (y : E),
            (∀ n, x n ∈ U n) ∧ y ∈ Metric.closedBall 0 1 ∧ 1 - ε ≤ ‖y‖ ∧
            (∀ n, x n + y ∈ Metric.closedBall 0 1 ∧ x n - y ∈ Metric.closedBall 0 1)) := by
    intro h
    obtain ⟨p, hp⟩ := c0_sum_not_uniformConvex_of_relWeaklyOpen_ssd2p h
    have hp1 : (1 : ℝ) < (((p + 2 : ℕ) : ℝ≥0∞)).toReal := by
      rw [ENNReal.toReal_natCast]; push_cast; linarith
    have : Fact (1 ≤ ((p + 2 : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ p + 2)⟩
    exact hp (uniformConvexSpace_lp hp1)
  refine ⟨example_c0_sum_lp_hasTransfiniteSSD2P hκ hα, hrel, ?_⟩
  intro hassd
  refine hrel fun U _ _ hU ↦ ?_
  have h𝒰_card : #(Set.range U) < κ :=
    (Set.countable_range U).le_aleph0.trans_lt hκ
  obtain ⟨x, y, hxU, hyV, hxy⟩ := hasTransfiniteASSD2P_imp_relWeaklyOpen hκ hassd
    (Set.range U) h𝒰_card (by rintro _ ⟨n, rfl⟩; exact hU n)
    (Metric.closedBall 0 1) (Metric.mem_closedBall_self zero_le_one)
    ⟨Subset.rfl, Set.univ, isOpen_univ, by simp⟩
  have hy_norm : ‖y‖ = 1 := by simpa using hyV.2
  exact ⟨fun n ↦ x ⟨U n, ⟨n, rfl⟩⟩, y, fun n ↦ hxU ⟨U n, ⟨n, rfl⟩⟩, hyV.1,
    by rw [hy_norm]; linarith, fun n ↦ hxy ⟨U n, ⟨n, rfl⟩⟩⟩

private structure WeakNbhdIdx (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  U : Set (WeakSpace ℝ X)
  n : ℕ
  isOpen : IsOpen U
  zero_mem : (0 : WeakSpace ℝ X) ∈ U

/-- Proposition 2.11, `(ii) → (iii)`:
the relatively weakly open characterization at cardinality `< κ` (`κ > ℵ₀`) implies the weak net
characterization for every subset `A ⊆ S_X` of cardinality `< κ`. -/
theorem relWeaklyOpen_imp_net_characterization {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {κ : Cardinal.{u}}
    (hrel : ∀ (𝒰 : Set (Set X)), #𝒰 < κ →
      (∀ U ∈ 𝒰, U.Nonempty ∧ NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) U) →
      ∀ (V : Set X), (0 : X) ∈ V →
        NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) V →
        ∃ (x : 𝒰 → X) (y : X),
          (∀ U : 𝒰, x U ∈ U.1) ∧
          y ∈ V ∩ Metric.sphere (0 : X) 1 ∧
          (∀ U : 𝒰, x U + y ∈ Metric.closedBall (0 : X) 1 ∧
                    x U - y ∈ Metric.closedBall (0 : X) 1))
    (A : Set X) (hA : A ⊆ Metric.sphere (0 : X) 1) (hA_card : #A < κ) :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (y : A → ι → X) (z : ι → X),
      (∀ x : A, ∀ α : ι, y x α ∈ Metric.sphere (0 : X) 1) ∧
      (∀ α : ι, z α ∈ Metric.sphere (0 : X) 1) ∧
      (∀ x : A, Filter.Tendsto (fun α : ι ↦ ‖y x α + z α‖) Filter.atTop (𝓝 1) ∧
                Filter.Tendsto (fun α : ι ↦ ‖y x α - z α‖) Filter.atTop (𝓝 1)) ∧
      Filter.Tendsto (fun α : ι ↦ toWeakSpace ℝ X (z α)) Filter.atTop (𝓝 0) ∧
      (∀ x : A, Filter.Tendsto (fun α : ι ↦ toWeakSpace ℝ X (y x α)) Filter.atTop
        (𝓝 (toWeakSpace ℝ X x.1))) := by
  classical
  let instPre : Preorder (WeakNbhdIdx X) :=
    { le := fun a b ↦ b.U ⊆ a.U ∧ a.n ≤ b.n
      lt := fun a b ↦ (b.U ⊆ a.U ∧ a.n ≤ b.n) ∧ ¬(a.U ⊆ b.U ∧ b.n ≤ a.n)
      le_refl := fun _ ↦ ⟨Subset.rfl, le_rfl⟩
      le_trans := fun _ _ _ h1 h2 ↦ ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  let instDir : IsDirected (WeakNbhdIdx X) (· ≤ ·) :=
    { directed := fun a b ↦
        ⟨{ U := a.U ∩ b.U, n := max a.n b.n
           isOpen := a.isOpen.inter b.isOpen, zero_mem := ⟨a.zero_mem, b.zero_mem⟩ },
         ⟨inter_subset_left, le_max_left _ _⟩, ⟨inter_subset_right, le_max_right _ _⟩⟩ }
  let instNE : Nonempty (WeakNbhdIdx X) :=
    ⟨{ U := Set.univ, n := 0, isOpen := isOpen_univ, zero_mem := Set.mem_univ _ }⟩
  choose φ hφ_norm hφ_eval using fun x : A ↦
    exists_dual_vector ℝ x.1 (by rw [show ‖x.1‖ = 1 by simpa using hA x.2]; exact one_ne_zero)
  have step : ∀ α : WeakNbhdIdx X, ∃ (yα : A → X) (zα : X),
      (∀ x : A, yα x ∈ Metric.sphere (0 : X) 1) ∧
      zα ∈ Metric.sphere (0 : X) 1 ∧
      (∀ x : A, ‖yα x + zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) ∧
                1 - 2 * ((α.n + 3 : ℝ)⁻¹) ≤ ‖yα x + zα‖ ∧
                ‖yα x - zα‖ ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹) ∧
                1 - 2 * ((α.n + 3 : ℝ)⁻¹) ≤ ‖yα x - zα‖) ∧
      toWeakSpace ℝ X zα ∈ α.U ∧
      (∀ x : A, toWeakSpace ℝ X (yα x) - toWeakSpace ℝ X x.1 ∈
        {w : WeakSpace ℝ X | ∃ v ∈ α.U, ∃ d : X, ‖d‖ ≤ ((α.n + 3 : ℝ)⁻¹) ∧
          w = v + toWeakSpace ℝ X d}) := by
    intro α
    let η : ℝ := (α.n + 3 : ℝ)⁻¹
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_lt_half : η < 1 / 2 := by
      dsimp [η]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
    let Uof (x : A) : Set X :=
      Metric.closedBall (0 : X) 1 ∩
        toWeakSpace ℝ X ⁻¹' ((fun w : WeakSpace ℝ X ↦ w - toWeakSpace ℝ X x.1) ⁻¹' α.U ∩
          {w : WeakSpace ℝ X | 1 - η < φ x ((toWeakSpace ℝ X).symm w)})
    let 𝒰 : Set (Set X) := Set.range Uof
    have h𝒰_card : #𝒰 < κ := Cardinal.mk_range_le.trans_lt hA_card
    have h𝒰_open : ∀ U ∈ 𝒰, U.Nonempty ∧
        NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) U := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨x.1, mem_closedBall_zero_iff.mpr (le_of_eq (by simpa using hA x.2)),
        by simp [α.zero_mem], by simp [hφ_eval x, show ‖x.1‖ = 1 by simpa using hA x.2, hη_pos]⟩,
        NormedSpace.isRelWeaklyOpen_inter_preimage _ ?_⟩
      exact (α.isOpen.preimage (continuous_id.sub continuous_const)).inter
        (isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ X).flip (φ x)))
    let V : Set X := Metric.closedBall (0 : X) 1 ∩ toWeakSpace ℝ X ⁻¹' α.U
    have h0V : (0 : X) ∈ V := ⟨by simp, by simpa using α.zero_mem⟩
    have hV_open : NormedSpace.IsRelWeaklyOpen X (Metric.closedBall (0 : X) 1) V :=
      NormedSpace.isRelWeaklyOpen_inter_preimage _ α.isOpen
    obtain ⟨u, zα, hu_mem, hzV, huz_ball⟩ := hrel 𝒰 h𝒰_card h𝒰_open V h0V hV_open
    let ui (x : A) : X := u ⟨Uof x, ⟨x, rfl⟩⟩
    have hui_mem : ∀ x : A, ui x ∈ Uof x := fun x ↦ hu_mem ⟨Uof x, ⟨x, rfl⟩⟩
    have hui_gt : ∀ x : A, 1 - η < ‖ui x‖ := fun x ↦ by
      have hmem := hui_mem x
      simp only [Uof, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        LinearEquiv.symm_apply_apply] at hmem
      exact hmem.2.2.trans_le ((Real.le_norm_self _).trans
        (((φ x).le_opNorm _).trans (by rw [hφ_norm x, one_mul])))
    have hui_pos : ∀ x : A, 0 < ‖ui x‖ := fun x ↦ by linarith [hui_gt x]
    let yα (x : A) : X := ‖ui x‖⁻¹ • ui x
    have hyi_norm : ∀ x : A, ‖yα x‖ = 1 := fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hui_pos x).le),
        inv_mul_cancel₀ (hui_pos x).ne']
    have hyα_diff : ∀ x : A, ‖yα x - ui x‖ ≤ η := fun x ↦ by
      have h1 : yα x - ui x = (‖ui x‖⁻¹ - 1) • ui x := by dsimp [yα]; rw [sub_smul, one_smul]
      have hu_le1 : ‖ui x‖ ≤ 1 := by
        have hmem := hui_mem x
        simp only [Uof, mem_inter_iff, mem_closedBall_zero_iff] at hmem
        exact hmem.1
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (one_le_inv₀ (hui_pos x) |>.mpr hu_le1)), sub_mul, inv_mul_cancel₀ (hui_pos x).ne',
        one_mul]
      linarith [hui_gt x]
    refine ⟨yα, zα, fun x ↦ mem_sphere_zero_iff_norm.mpr (hyi_norm x), hzV.2, fun x ↦ ?_,
      hzV.1.2, fun x ↦ ?_⟩
    · have hpm_le : ∀ (w : X) (hw : ‖w‖ ≤ 1), ‖(yα x - ui x) + w‖ ≤ 1 + 2 * η := fun w hw ↦ by
        have ht := norm_add_le (yα x - ui x) w
        linarith [hyα_diff x]
      have hadd_le : ‖yα x + zα‖ ≤ 1 + 2 * η := by
        rw [show yα x + zα = (yα x - ui x) + (ui x + zα) by abel]
        exact hpm_le _ (by simpa using (huz_ball ⟨Uof x, ⟨x, rfl⟩⟩).1)
      have hsub_le : ‖yα x - zα‖ ≤ 1 + 2 * η := by
        rw [show yα x - zα = (yα x - ui x) + (ui x - zα) by abel]
        exact hpm_le _ (by simpa using (huz_ball ⟨Uof x, ⟨x, rfl⟩⟩).2)
      have h2 : (2 : ℝ) ≤ ‖yα x + zα‖ + ‖yα x - zα‖ := by
        calc (2 : ℝ) = ‖(2 : ℝ) • yα x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), hyi_norm x, mul_one]
          _ = ‖(yα x + zα) + (yα x - zα)‖ := by congr 1; rw [two_smul]; abel
          _ ≤ ‖yα x + zα‖ + ‖yα x - zα‖ := norm_add_le _ _
      exact ⟨hadd_le, by linarith, hsub_le, by linarith⟩
    · have hmem := hui_mem x
      simp only [Uof, mem_inter_iff, mem_preimage, mem_ofPred_eq] at hmem
      refine ⟨toWeakSpace ℝ X (ui x) - toWeakSpace ℝ X x.1, hmem.2.1, yα x - ui x,
        hyα_diff x, ?_⟩
      rw [map_sub]; abel
  choose y z hy_sph hz_sph hnorm_bounds hz_weak hy_weak using step
  have ht_inv : Tendsto (fun α : WeakNbhdIdx X ↦ ((α.n + 3 : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [tendsto_def]; intro S hS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ε⁻¹
    rw [Filter.mem_atTop_sets]
    refine ⟨{ U := Set.univ, n := k₀, isOpen := isOpen_univ, zero_mem := Set.mem_univ _ },
      fun α hα ↦ hball ?_⟩
    have hk_le : (k₀ : ℝ) ≤ α.n := Nat.cast_le.mpr hα.2
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity),
      inv_lt_comm₀ (by positivity) hε]
    linarith
  have hweak_conv : ∀ (W₀ : Set (WeakSpace ℝ X)), IsOpen W₀ → (0 : WeakSpace ℝ X) ∈ W₀ →
      ∃ α₀ : WeakNbhdIdx X, ∀ α : WeakNbhdIdx X, α₀ ≤ α →
        {w : WeakSpace ℝ X | ∃ v ∈ α.U, ∃ d : X, ‖d‖ ≤ ((α.n + 3 : ℝ)⁻¹) ∧
          w = v + toWeakSpace ℝ X d} ⊆ W₀ := by
    intro W₀ hW₀ h0W₀
    obtain ⟨W₁, W₂, hW₁, hW₂, h0W₁, h0W₂, hsum_sub⟩ :=
      isOpen_prod_iff.mp (continuous_add.isOpen_preimage W₀ hW₀) 0 0 (by simpa using h0W₀)
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp ((toWeakSpaceCLM ℝ X).continuous.isOpen_preimage W₂ hW₂) 0
        (by simpa using h0W₂)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt r⁻¹
    refine ⟨{ U := W₁, n := k₀, isOpen := hW₁, zero_mem := h0W₁ },
      fun α hα w ⟨v, hv, d, hd, hw_eq⟩ ↦ ?_⟩
    have hk_le : (k₀ : ℝ) ≤ α.n := Nat.cast_le.mpr hα.2
    have hd_lt : ‖d‖ < r := hd.trans_lt (by rw [inv_lt_comm₀ (by positivity) hr_pos]; linarith)
    have hmem2 : toWeakSpaceCLM ℝ X d ∈ W₂ :=
      hr_ball (by simpa [dist_zero_right] using hd_lt : dist d 0 < r)
    exact hw_eq ▸ hsum_sub (Set.mk_mem_prod (hα.1 hv) hmem2)
  have htend_pm (f : WeakNbhdIdx X → ℝ)
      (hlo : ∀ α, 1 - 2 * ((α.n + 3 : ℝ)⁻¹) ≤ f α)
      (hhi : ∀ α, f α ≤ 1 + 2 * ((α.n + 3 : ℝ)⁻¹)) : Tendsto f atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun α : WeakNbhdIdx X ↦ 1 - 2 * ((α.n + 3 : ℝ)⁻¹))
      (h := fun α : WeakNbhdIdx X ↦ 1 + 2 * ((α.n + 3 : ℝ)⁻¹))
      (by simpa using tendsto_const_nhds.sub (ht_inv.const_mul 2))
      (by simpa using tendsto_const_nhds.add (ht_inv.const_mul 2)) hlo hhi
  refine ⟨WeakNbhdIdx X, instPre, instDir, instNE, fun x α ↦ y α x, z,
    fun x α ↦ hy_sph α x, hz_sph, fun x ↦ ⟨htend_pm _ (fun α ↦ (hnorm_bounds α x).2.1)
      (fun α ↦ (hnorm_bounds α x).1), htend_pm _ (fun α ↦ (hnorm_bounds α x).2.2.2)
      (fun α ↦ (hnorm_bounds α x).2.2.1)⟩, ?_, fun x ↦ ?_⟩
  · rw [_root_.tendsto_nhds]; intro W₀ hW₀ h0W₀
    obtain ⟨α₀, hα₀⟩ := hweak_conv W₀ hW₀ h0W₀
    exact Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦
      hα₀ α hα ⟨toWeakSpace ℝ X (z α), hz_weak α, 0, by rw [norm_zero]; positivity, by simp⟩⟩
  · rw [_root_.tendsto_nhds]; intro W₀ hW₀ hxW₀
    let W₀' : Set (WeakSpace ℝ X) := (fun w ↦ w + toWeakSpace ℝ X x.1) ⁻¹' W₀
    obtain ⟨α₀, hα₀⟩ := hweak_conv W₀' (hW₀.preimage (continuous_id.add continuous_const))
      (by simpa [W₀'] using hxW₀)
    exact Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦ by
      simpa [W₀', sub_add_cancel] using hα₀ α hα (hy_weak α x)⟩

/-- Proposition 2.11 (`\label{proposition: characterization k-ssd2p}`, line 384): the reverse
implication `(iii) → (ii)` fails in general: when `#α = κ` (`κ > ℵ₀`), $\ell_\infty(\alpha)$
satisfies the weak net condition `(iii)` for every subset of cardinality `< κ⁺`, yet fails the
relatively weakly open condition `(ii)` at `κ⁺`. -/
theorem not_net_characterization_imp_relWeaklyOpen {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    (∀ (A : Set (lp (fun _ : α ↦ ℝ) ∞)), A ⊆ Metric.sphere 0 1 → #A < Order.succ κ →
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (y : A → ι → lp (fun _ : α ↦ ℝ) ∞) (z : ι → lp (fun _ : α ↦ ℝ) ∞),
        (∀ x : A, ∀ s : ι, y x s ∈ Metric.sphere 0 1) ∧
        (∀ s : ι, z s ∈ Metric.sphere 0 1) ∧
        (∀ x : A, Filter.Tendsto (fun s : ι ↦ ‖y x s + z s‖) Filter.atTop (𝓝 1) ∧
                  Filter.Tendsto (fun s : ι ↦ ‖y x s - z s‖) Filter.atTop (𝓝 1)) ∧
        Filter.Tendsto (fun s : ι ↦ toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) (z s))
          Filter.atTop (𝓝 0) ∧
        (∀ x : A, Filter.Tendsto (fun s : ι ↦ toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) (y x s))
          Filter.atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : α ↦ ℝ) ∞) x.1)))) ∧
    ¬ (∀ (𝒰 : Set (Set (lp (fun _ : α ↦ ℝ) ∞))), #𝒰 < Order.succ κ →
        (∀ U ∈ 𝒰, U.Nonempty ∧
          NormedSpace.IsRelWeaklyOpen (lp (fun _ : α ↦ ℝ) ∞) (Metric.closedBall 0 1) U) →
        ∀ (V : Set (lp (fun _ : α ↦ ℝ) ∞)), (0 : lp (fun _ : α ↦ ℝ) ∞) ∈ V →
          NormedSpace.IsRelWeaklyOpen (lp (fun _ : α ↦ ℝ) ∞) (Metric.closedBall 0 1) V →
          ∃ (x : 𝒰 → lp (fun _ : α ↦ ℝ) ∞) (y : lp (fun _ : α ↦ ℝ) ∞),
            (∀ U : 𝒰, x U ∈ U.1) ∧
            y ∈ V ∩ Metric.sphere 0 1 ∧
            (∀ U : 𝒰, x U + y ∈ Metric.closedBall 0 1 ∧
                      x U - y ∈ Metric.closedBall 0 1)) := by
  classical
  refine ⟨fun A hA _ ↦ example_lp_infty_net_characterization hκ hα A hA, fun hrel ↦ ?_⟩
  let E := lp (fun _ : α ↦ ℝ) ∞
  let Uof (i : α) : Set E := {f ∈ Metric.closedBall (0 : E) 1 | (3 / 4 : ℝ) < f i}
  let 𝒰 : Set (Set E) := Set.range Uof
  have h𝒰_card : #𝒰 < Order.succ κ :=
    (Cardinal.mk_range_le.trans_eq hα).trans_lt (Order.lt_succ κ)
  have h𝒰_open : ∀ U ∈ 𝒰, U.Nonempty ∧ NormedSpace.IsRelWeaklyOpen E (Metric.closedBall 0 1) U := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨lp.single (E := fun _ : α ↦ ℝ) ∞ i 1,
      mem_closedBall_zero_iff.mpr (by rw [lp.norm_single (by norm_num), norm_one]),
      by simp; norm_num⟩, ?_⟩
    have hset : Uof i =
        {f ∈ Metric.closedBall (0 : E) 1 | ∀ _ : Unit, (3 / 4 : ℝ) < lp.evalCLM ℝ _ ∞ i f} := by
      ext f; simp [Uof]
    rw [hset]
    exact NormedSpace.isRelWeaklyOpen_closedBall_gt
      (fun _ : Unit ↦ lp.evalCLM ℝ (fun _ : α ↦ ℝ) ∞ i) (fun _ : Unit ↦ (3 / 4 : ℝ))
  obtain ⟨x, y, hx_mem, hy_mem, hxy_ball⟩ :=
    hrel 𝒰 h𝒰_card h𝒰_open (Metric.closedBall (0 : E) 1) (by simp) (by simp)
  have hy_norm : ‖y‖ = 1 := by simpa using hy_mem.2
  have hex_i : ∃ i : α, (1 / 2 : ℝ) < ‖y i‖ := by
    by_contra hnone
    push Not at hnone
    have hle : ‖y‖ ≤ 1 / 2 := lp.norm_le_of_forall_le (by norm_num) hnone
    linarith
  obtain ⟨i, hi_gt⟩ := hex_i
  let xi : E := x ⟨Uof i, ⟨i, rfl⟩⟩
  have hxi_gt : (3 / 4 : ℝ) < xi i := (hx_mem ⟨Uof i, ⟨i, rfl⟩⟩).2
  have hadd_i : ‖xi i + y i‖ ≤ 1 :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (xi + y) i).trans
      (by simpa using (hxy_ball ⟨Uof i, ⟨i, rfl⟩⟩).1)
  have hsub_i : ‖xi i - y i‖ ≤ 1 :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (xi - y) i).trans
      (by simpa using (hxy_ball ⟨Uof i, ⟨i, rfl⟩⟩).2)
  rw [Real.norm_eq_abs, abs_le] at hadd_i hsub_i
  rw [Real.norm_eq_abs] at hi_gt
  by_cases hyi : 0 ≤ y i
  · rw [abs_of_nonneg hyi] at hi_gt; linarith
  · rw [abs_of_neg (not_le.mp hyi)] at hi_gt; linarith

private lemma lp_infty_hasTransfiniteASSD2P {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    HasTransfiniteASSD2P (lp (fun _ : α ↦ ℝ) ∞) κ := by
  classical
  let E := lp (fun _ : α ↦ ℝ) ∞
  intro A hA_sph hA_card
  let suppUnion : Set α := ⋃ φ : A, {i : α | φ.1 (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) ≠ 0}
  have hsupp_lt : #suppUnion < κ := by
    by_cases hA_empty : IsEmpty A
    · simp [suppUnion, pos_of_gt hκ]
    · have : Nonempty A := not_isEmpty_iff.mp hA_empty
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      have hcount : ∀ φ : A,
          #({i : α | φ.1 (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) ≠ 0} : Set α) ≤ ℵ₀ :=
        fun φ ↦ Cardinal.le_aleph0_iff_set_countable.mpr
          ((lp_infty_summable_abs_eval_single φ.1).countable_support.mono fun i hi ↦ by
            simpa [Function.mem_support, abs_eq_zero] using hi)
      exact ((mul_le_mul_of_nonneg_left (ciSup_le hcount) zero_le).trans_lt
        (Cardinal.mul_lt_of_lt hκ.le hA_card hκ))
  obtain ⟨μ, hμ⟩ := Set.nonempty_compl.mpr fun huniv : suppUnion = Set.univ ↦
    lt_irrefl κ (by rwa [huniv, Cardinal.mk_univ, hα] at hsupp_lt)
  have hφμ : ∀ φ ∈ A, φ (lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1) = 0 := fun φ hφA ↦ by
    by_contra hne; exact hμ (Set.mem_iUnion.mpr ⟨⟨φ, hφA⟩, hne⟩)
  let y : E := lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1
  refine ⟨{x ∈ Metric.sphere (0 : E) 1 | x μ = 0}, y, fun _ hx ↦ hx.1, ?_, ?_, fun x hx ↦ ?_⟩
  · intro r hr φ hφA
    obtain ⟨x₀', hx₀'_sph, hx₀'_gt⟩ :=
      exists_sphere_eval_ge_of_unit (by simpa using hA_sph hφA) hr.2
    have hx₀'_le : ‖x₀'‖ ≤ 1 := le_of_eq (by simpa using hx₀'_sph)
    let x₁ : E := x₀' - lp.single (E := fun _ : α ↦ ℝ) ∞ μ (x₀' μ)
    have hx₁_μ : x₁ μ = 0 := by dsimp [x₁]; simp
    have hx₁_le : ‖x₁‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k ↦ by
      dsimp [x₁]; by_cases hk : k = μ
      · subst hk; simp
      · rw [Pi.single_eq_of_ne hk, sub_zero]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x₀' k).trans hx₀'_le
    have hφ_x₁ : φ x₁ = φ x₀' := by
      dsimp [x₁]
      have hsmul : lp.single (E := fun _ : α ↦ ℝ) ∞ μ (x₀' μ) =
          x₀' μ • lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1 := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [map_sub, hsmul, map_smul, hφμ φ hφA, smul_eq_mul, mul_zero, sub_zero]
    have hx₁_pos : 0 < ‖x₁‖ := by
      by_contra hle0
      have hx10 : x₁ = 0 := norm_le_zero_iff.mp (not_lt.mp hle0)
      rw [hx10, map_zero] at hφ_x₁; linarith [hr.1]
    refine ⟨‖x₁‖⁻¹ • x₁, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx₁_pos.le), inv_mul_cancel₀ hx₁_pos.ne']
    · change ‖x₁‖⁻¹ * x₁ μ = 0; rw [hx₁_μ, mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hx₁_pos, mul_comm, hφ_x₁]
      linarith [mul_le_mul_of_nonneg_left hx₁_le hr.1.le]
  · rw [mem_sphere_zero_iff_norm]; dsimp [y]; rw [lp.norm_single (by norm_num), norm_one]
  · have hx1 : ‖x‖ = 1 := by simpa using hx.1
    have hpm : ∀ (sgn : ℝ), |sgn| = 1 → x + sgn • y ∈ Metric.sphere (0 : E) 1 := fun sgn hs ↦ by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_) ?_
      · rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [y]; by_cases hk : k = μ
        · subst hk; simp [hx.2, hs]
        · rw [Pi.single_eq_of_ne hk, mul_zero, add_zero]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans hx1.le
      · calc (1 : ℝ) = ‖(x + sgn • y) μ‖ := by
              rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              dsimp [y]; simp [hx.2, hs]
          _ ≤ ‖x + sgn • y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x + sgn • y) μ
    exact ⟨by simpa using hpm 1 (by norm_num),
      by simpa [sub_eq_add_neg, neg_one_smul] using hpm (-1) (by norm_num)⟩

/-- Non-vacuity witness for Theorem 2.9 (`c0_sum_not_uniformConvex_of_relWeaklyOpen_ssd2p`):
the countable $c_0$-direct sum with $0$-th summand $\ell_\infty(\mathbb{R})$ and trivial
higher summands satisfies the countable relatively weakly open characterization of
$\mathrm{SSD2P}$. -/
theorem c0_sum_relWeaklyOpen_ssd2p_nonvacuous :
    ∃ (X : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (X n)) (_ : ∀ n, NormedSpace ℝ (X n)),
      ∀ (U : ℕ → Set (C0DirectSum ℝ X)) (ε : ℝ), 0 < ε →
        (∀ n, (U n).Nonempty ∧
          NormedSpace.IsRelWeaklyOpen (C0DirectSum ℝ X)
            (Metric.closedBall (0 : C0DirectSum ℝ X) 1) (U n)) →
        ∃ (x : ℕ → C0DirectSum ℝ X) (y : C0DirectSum ℝ X),
          (∀ n, x n ∈ U n) ∧
          y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 ∧
          1 - ε ≤ ‖y‖ ∧
          (∀ n, x n + y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1 ∧
                x n - y ∈ Metric.closedBall (0 : C0DirectSum ℝ X) 1) := by
  let X : ℕ → Type := fun | 0 => lp (fun _ : ℝ ↦ ℝ) ∞ | _ + 1 => PUnit
  let instGrp : ∀ n, NormedAddCommGroup (X n) := fun | 0 => inferInstance | _ + 1 => inferInstance
  let instSpc : ∀ n, NormedSpace ℝ (X n) := fun | 0 => inferInstance | _ + 1 => inferInstance
  refine ⟨X, instGrp, instSpc, fun U _ _ hU ↦ ?_⟩
  let s0 : lp (fun _ : ℝ ↦ ℝ) ∞ →ₗᵢ[ℝ] C0DirectSum ℝ X := C0DirectSum.singleLI (𝕜 := ℝ) (X := X) 0
  let e : lp (fun _ : ℝ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] C0DirectSum ℝ X :=
    { toLinearEquiv :=
        { toFun := s0, invFun := fun x ↦ x 0
          map_add' := s0.map_add, map_smul' := s0.map_smul
          left_inv := fun v ↦ C0DirectSum.single_eq_same (𝕜 := ℝ) (X := X) 0 v
          right_inv := fun x ↦ by
            apply C0DirectSum.ext; funext n; rcases n with _ | n
            · exact C0DirectSum.single_eq_same (𝕜 := ℝ) (X := X) 0 (x 0)
            · exact Subsingleton.elim _ _ }
      norm_map' := s0.norm_map }
  have hc0 : HasTransfiniteASSD2P (C0DirectSum ℝ X) 𝔠 :=
    (LinearIsometryEquiv.hasTransfiniteASSD2P_iff e 𝔠).mp
      (lp_infty_hasTransfiniteASSD2P Cardinal.aleph0_lt_continuum Cardinal.mk_real)
  obtain ⟨x, y, hxU, hyV, hxy⟩ := hasTransfiniteASSD2P_imp_relWeaklyOpen
    Cardinal.aleph0_lt_continuum hc0
    (Set.range U) ((Set.countable_range U).le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)
    (by rintro _ ⟨n, rfl⟩; exact hU n)
    (Metric.closedBall 0 1) (Metric.mem_closedBall_self zero_le_one)
    ⟨Subset.rfl, Set.univ, isOpen_univ, by simp⟩
  have hy_norm : ‖y‖ = 1 := by simpa using hyV.2
  exact ⟨fun n ↦ x ⟨U n, ⟨n, rfl⟩⟩, y, fun n ↦ hxU ⟨U n, ⟨n, rfl⟩⟩, hyV.1,
    by rw [hy_norm]; linarith, fun n ↦ hxy ⟨U n, ⟨n, rfl⟩⟩⟩

end RemarkAndProposition

end Papers.arxiv_2302_14414

