module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import PaperLib.Analysis.Convex.Majorization

/-!
# Karamata's Inequality and Strict-Convexity Equality Characterization

This module formalizes Karamata's weak-submajorization inequality on an open real interval
`(a, b)` together with its equality characterization under strict convexity, as stated and used in
`arXiv:2312.12535v1` under standard Lean axioms. We also derive the unsorted two-point (`n = 2`)
corollary for convex nondecreasing functions on `(a, b)` and on `ℝ`, plus a concrete `Fin 2`
non-vacuity and strict-inequality witness.

## Main declarations

* `Papers.«arxiv-2312.12535».karamata_inequality`,
  `Papers.«arxiv-2312.12535».karamata_inequality_of_sum_Iic_le`: Karamata's inequality for convex
  nondecreasing `φ` on `Set.Ioo a b` (split `(b)` + `(c)` and unified prefix-sum forms).
* `Papers.«arxiv-2312.12535».karamata_eq_iff`,
  `Papers.«arxiv-2312.12535».karamata_eq_iff_of_sum_Iic_le`: strict-convexity equality
  characterization `∑ i, φ (x i) = ∑ i, φ (y i) ↔ x = y`.
* `Papers.«arxiv-2312.12535».karamata_pair_le_Ioo`,
  `Papers.«arxiv-2312.12535».karamata_pair_le`: unsorted two-point (`n = 2`) Karamata inequalities
  on `Set.Ioo a b` and on `ℝ`.
* `Papers.«arxiv-2312.12535».exists_karamata_strict`: concrete `Fin 2` strict-inequality witness.

## Source correspondence

Read against `main.tex` (`arXiv:2312.12535v1`):

* `\label{karamata}` / `\label{karamata ineq}` (Lemma 5.1, `main.tex:339-351`):
  `karamata_inequality`, `karamata_inequality_of_sum_Iic_le`, `karamata_eq_iff`,
  `karamata_eq_iff_of_sum_Iic_le`.
* `\label{karamata phi}` (two-point reduction in Proposition 5.4(a), `main.tex:441-443`):
  `karamata_pair_le_Ioo`, `karamata_pair_le`.
-/

public section

namespace Papers.arxiv_2312_12535

/-! ### Prefix-sum and weak-submajorization bridges -/

private lemma sum_Iic_zero_fin {n : ℕ} (h0 : 0 < n) (x : Fin n → ℝ) :
    ∑ i ∈ Finset.Iic (⟨0, h0⟩ : Fin n), x i = x ⟨0, h0⟩ := by
  have hIic : Finset.Iic (⟨0, h0⟩ : Fin n) = {⟨0, h0⟩} := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [hIic, Finset.sum_singleton]

private lemma forall_sum_Iic_le_iff {n : ℕ} {x y : Fin n → ℝ} :
    ((∀ h0 : 0 < n, x ⟨0, h0⟩ ≤ y ⟨0, h0⟩) ∧
        ∀ k : Fin n, 1 ≤ k.1 → ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) ↔
      ∀ k : Fin n, ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i := by
  refine ⟨fun ⟨hb, hc⟩ k ↦ ?_, fun h ↦ ⟨fun h0 ↦ ?_, fun k _ ↦ h k⟩⟩
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk_eq : k = ⟨0, k.pos⟩ := Fin.ext hk0
      rw [hk_eq, sum_Iic_zero_fin, sum_Iic_zero_fin]
      exact hb k.pos
    · exact hc k hkpos
  · simpa only [sum_Iic_zero_fin] using h ⟨0, h0⟩

private lemma weaklySubmajorizedBy_of_antitone_sum_Iic_le {n : ℕ} {x y : Fin n → ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (h_prefix : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) :
    TauCeti.WeaklySubmajorizedBy x y := by
  rw [TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hx_anti, TauCeti.decSort_eq_self_of_antitone hy_anti]
  exact h_prefix

/-! ### Karamata's inequality on `(a, b)` -/

/-- **Karamata's inequality (unified prefix-sum form):** if `φ` is convex and nondecreasing on
`(a, b)`, and `x, y : Fin n → ℝ` are antitone tuples in `(a, b)` such that every prefix sum of `x`
is at most the corresponding prefix sum of `y`, then `∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem karamata_inequality_of_sum_Iic_le {n : ℕ} {φ : ℝ → ℝ} {a b : ℝ} {x y : Fin n → ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ioo a b) φ) (hφ_mono : MonotoneOn φ (Set.Ioo a b))
    (hx_mem : ∀ i, x i ∈ Set.Ioo a b) (hy_mem : ∀ i, y i ∈ Set.Ioo a b)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (h_prefix : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) :=
  ((weaklySubmajorizedBy_of_antitone_sum_Iic_le hx_anti hy_anti h_prefix).comp_convexOn_mono
    hφ_conv hφ_mono hx_mem hy_mem).sum_le

/-- **Karamata's inequality:** if `φ` is convex and nondecreasing on `(a, b)`, and
`x, y : Fin n → ℝ` are nonincreasing tuples in `(a, b)` satisfying `x₀ ≤ y₀` (when `0 < n`) and
`∑_{i ≤ k} x i ≤ ∑_{i ≤ k} y i` for all `k` with `1 ≤ k.1`, then
`∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem karamata_inequality {n : ℕ} {φ : ℝ → ℝ} {a b : ℝ} {x y : Fin n → ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ioo a b) φ) (hφ_mono : MonotoneOn φ (Set.Ioo a b))
    (hx_mem : ∀ i, x i ∈ Set.Ioo a b) (hy_mem : ∀ i, y i ∈ Set.Ioo a b)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hb : ∀ h0 : 0 < n, x ⟨0, h0⟩ ≤ y ⟨0, h0⟩)
    (hc : ∀ k : Fin n, 1 ≤ k.1 → ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) :=
  karamata_inequality_of_sum_Iic_le hφ_conv hφ_mono hx_mem hy_mem hx_anti hy_anti
    (forall_sum_Iic_le_iff.mp ⟨hb, hc⟩)

/-! ### Equality case under strict convexity -/

private lemma strictMonoOn_of_strictConvexOn_of_monotoneOn {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ s φ) (hφ_mono : MonotoneOn φ s) :
    StrictMonoOn φ s := by
  intro u hu v hv huv
  set m : ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm : m ∈ s := hφ_sconv.1 hu hv (by norm_num) (by norm_num) (by norm_num)
  have h1 : φ u ≤ φ m := hφ_mono hu hm (by simp only [m, smul_eq_mul]; linarith)
  have h2 : φ m < (1 / 2 : ℝ) • φ u + (1 / 2 : ℝ) • φ v :=
    hφ_sconv.2 hu hv huv.ne (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h2
  linarith

private lemma sum_comp_lt_of_isAntitoneRobinHoodStep_ne {n : ℕ} {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ s φ) {w v : Fin n → ℝ} (hw_mem : ∀ k, w k ∈ s)
    (hstep : TauCeti.IsAntitoneRobinHoodStep w v) (hwv : w ≠ v) :
    ∑ k, φ (v k) < ∑ k, φ (w k) := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with
    ⟨_, hv_anti, i, j, δ, hij, hδ_nonneg, _, hv_eq⟩
  have hij_ne : i ≠ j := hij.ne
  have hδ_ne : δ ≠ 0 := fun hδ0 ↦ hwv <| funext fun k ↦ by
    rw [hv_eq, hδ0]
    by_cases hki : k = i
    · subst hki; simp [TauCeti.robinHood_apply_left w hij_ne]
    · by_cases hkj : k = j
      · subst hkj; simp [TauCeti.robinHood_apply_right w hij_ne]
      · rw [TauCeti.robinHood_apply_of_ne w hki hkj]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg hδ_ne.symm
  have hvi : v i = w i - δ := by rw [hv_eq, TauCeti.robinHood_apply_left w hij_ne]
  have hvj : v j = w j + δ := by rw [hv_eq, TauCeti.robinHood_apply_right w hij_ne]
  have hv_ji : v j ≤ v i := hv_anti hij.le
  have hdiff_pos : 0 < w i - w j := by linarith
  have hδ_lt : δ < w i - w j := by linarith
  have hwij_ne : w i ≠ w j := hdiff_pos.ne' ∘ sub_eq_zero.mpr
  set t : ℝ := δ / (w i - w j); set r : ℝ := 1 - t
  have ht_pos : 0 < t := div_pos hδ_pos hdiff_pos
  have hr_pos : 0 < r := sub_pos.mpr ((div_lt_one hdiff_pos).mpr hδ_lt)
  have hrt : r + t = 1 := sub_add_cancel 1 t
  have hdiff_ne : w i - w j ≠ 0 := hdiff_pos.ne'
  have hvi_c : v i = r • w i + t • w j := by simp only [hvi, r, t, smul_eq_mul]; field_simp; ring
  have hvj_c : v j = t • w i + r • w j := by simp only [hvj, r, t, smul_eq_mul]; field_simp; ring
  have hφ_vi : φ (v i) < r • φ (w i) + t • φ (w j) :=
    hvi_c ▸ hφ_sconv.2 (hw_mem i) (hw_mem j) hwij_ne hr_pos ht_pos hrt
  have hφ_vj : φ (v j) < t • φ (w i) + r • φ (w j) :=
    hvj_c ▸ hφ_sconv.2 (hw_mem i) (hw_mem j) hwij_ne ht_pos hr_pos (add_comm r t ▸ hrt)
  have hpair_lt : φ (v i) + φ (v j) < φ (w i) + φ (w j) := by
    simp only [smul_eq_mul] at hφ_vi hφ_vj
    have hc : (r * φ (w i) + t * φ (w j)) + (t * φ (w i) + r * φ (w j)) =
        (r + t) * (φ (w i) + φ (w j)) := by ring
    rw [hrt, one_mul] at hc; linarith
  set R : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
  have hv_split : ∑ k, φ (v k) = φ (v i) + (φ (v j) + ∑ k ∈ R, φ (v k)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ φ (v k)) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ φ (v k)) hj_mem]
  have hw_split : ∑ k, φ (w k) = φ (w i) + (φ (w j) + ∑ k ∈ R, φ (w k)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ φ (w k)) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ φ (w k)) hj_mem]
  have hrest_eq : ∑ k ∈ R, φ (v k) = ∑ k ∈ R, φ (w k) := Finset.sum_congr rfl fun k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hv_eq, TauCeti.robinHood_apply_of_ne w hki hkj]
  linarith

private lemma eq_of_antitone_chain {m : ℕ} {α : Type*} (c : Fin (m + 1) → α) (S : α → ℝ)
    (hle : ∀ k : Fin m, S (c k.succ) ≤ S (c k.castSucc))
    (hstrict : ∀ k : Fin m, c k.castSucc ≠ c k.succ → S (c k.succ) < S (c k.castSucc))
    (hend : S (c (Fin.last m)) = S (c 0)) : c (Fin.last m) = c 0 := by
  have hle0 : ∀ {p : ℕ} (d : Fin (p + 1) → α),
      (∀ k : Fin p, S (d k.succ) ≤ S (d k.castSucc)) → ∀ q : Fin (p + 1), S (d q) ≤ S (d 0) :=
    fun _ hd ↦ Fin.induction le_rfl fun k ih ↦ (hd k).trans ih
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpref_le : S (c (Fin.last m).castSucc) ≤ S (c 0) := hle0 c hle (Fin.last m).castSucc
    have hlast_le : S (c (Fin.last (m + 1))) ≤ S (c (Fin.last m).castSucc) := hle (Fin.last m)
    have hstep_eq : c (Fin.last m).castSucc = c (Fin.last (m + 1)) := by
      by_contra hne
      have hlt : S (c (Fin.last (m + 1))) < S (c (Fin.last m).castSucc) :=
        hstrict (Fin.last m) hne
      linarith
    have hpref_end : S (c (Fin.last m).castSucc) = S (c 0) := by linarith
    exact hstep_eq.symm.trans <| ih (fun q ↦ c q.castSucc) (fun k ↦ hle k.castSucc)
      (fun k ↦ hstrict k.castSucc) hpref_end

private lemma eq_of_majorizedBy_of_sum_comp_eq {n : ℕ} {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ s φ) {u y : Fin n → ℝ}
    (hu_anti : Antitone u) (hy_anti : Antitone y) (hy_mem : ∀ i, y i ∈ s)
    (huy : TauCeti.MajorizedBy u y) (hsum_eq : ∑ i, φ (u i) = ∑ i, φ (y i)) :
    u = y := by
  obtain ⟨m, c, _, _, hc0, hclast, _, hcstep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hu_anti hy_anti huy
  have hc_mem : ∀ q : Fin (m + 1), ∀ i, c q i ∈ s :=
    Fin.induction (by simpa only [hc0] using hy_mem) fun k ih i ↦
      (hcstep k).majorizedBy.mem_of_convex hφ_sconv.1 ih i
  have hle : ∀ k : Fin m, ∑ i, φ (c k.succ i) ≤ ∑ i, φ (c k.castSucc i) := fun k ↦
    (hcstep k).majorizedBy.sum_comp_le_of_convexOn hφ_sconv.convexOn (hc_mem k.castSucc)
  have hstrict : ∀ k : Fin m,
      c k.castSucc ≠ c k.succ → ∑ i, φ (c k.succ i) < ∑ i, φ (c k.castSucc i) := fun k hne ↦
    sum_comp_lt_of_isAntitoneRobinHoodStep_ne hφ_sconv (hc_mem k.castSucc) (hcstep k) hne
  have hchain_eq := eq_of_antitone_chain c (fun v ↦ ∑ i, φ (v i)) hle hstrict
    (by simpa only [hclast, hc0] using hsum_eq)
  simpa only [hclast, hc0] using hchain_eq

/-- **Equality characterization in Karamata's inequality (unified prefix-sum form):** if `φ` is
strictly convex and nondecreasing on `(a, b)`, and `x, y : Fin n → ℝ` are antitone tuples in
`(a, b)` with `∑_{i ≤ k} x i ≤ ∑_{i ≤ k} y i` for every `k`, then
`∑ i, φ (x i) = ∑ i, φ (y i)` holds if and only if `x = y`. -/
theorem karamata_eq_iff_of_sum_Iic_le {n : ℕ} {φ : ℝ → ℝ} {a b : ℝ} {x y : Fin n → ℝ}
    (hφ_sconv : StrictConvexOn ℝ (Set.Ioo a b) φ) (hφ_mono : MonotoneOn φ (Set.Ioo a b))
    (hx_mem : ∀ i, x i ∈ Set.Ioo a b) (hy_mem : ∀ i, y i ∈ Set.Ioo a b)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (h_prefix : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) :
    ∑ i, φ (x i) = ∑ i, φ (y i) ↔ x = y := by
  refine ⟨fun hsum_eq ↦ ?_, fun hxy ↦ by rw [hxy]⟩
  obtain ⟨u₀, hxu₀, hu₀y⟩ :=
    (weaklySubmajorizedBy_of_antitone_sum_Iic_le hx_anti hy_anti h_prefix).exists_le_majorizedBy
  set u : Fin n → ℝ := TauCeti.decSort u₀
  have hu_anti : Antitone u := TauCeti.decSort_antitone u₀
  have hxu : x ≤ u := by
    simpa only [TauCeti.decSort_eq_self_of_antitone hx_anti] using TauCeti.decSort_mono hxu₀
  have huy : TauCeti.MajorizedBy u y := by
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort u₀
    change TauCeti.MajorizedBy (TauCeti.decSort u₀) y
    exact hσ ▸ hu₀y.comp_perm_left σ
  have hu_mem : ∀ i, u i ∈ Set.Ioo a b := huy.mem_of_convex hφ_sconv.1 hy_mem
  have hφ_xu_pt : ∀ i, φ (x i) ≤ φ (u i) := fun i ↦ hφ_mono (hx_mem i) (hu_mem i) (hxu i)
  have hsum_xu : ∑ i, φ (x i) ≤ ∑ i, φ (u i) := Finset.sum_le_sum fun i _ ↦ hφ_xu_pt i
  have hsum_uy : ∑ i, φ (u i) ≤ ∑ i, φ (y i) :=
    huy.sum_comp_le_of_convexOn hφ_sconv.convexOn hy_mem
  have hsum_xu_eq : ∑ i, φ (x i) = ∑ i, φ (u i) := by linarith
  have hsum_uy_eq : ∑ i, φ (u i) = ∑ i, φ (y i) := by linarith
  have hφ_smono := strictMonoOn_of_strictConvexOn_of_monotoneOn hφ_sconv hφ_mono
  have hφ_eq_pt : ∀ i, φ (x i) = φ (u i) := fun i ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hφ_xu_pt j).mp hsum_xu_eq i (Finset.mem_univ i)
  have hx_eq_u : x = u := funext fun i ↦ hφ_smono.injOn (hx_mem i) (hu_mem i) (hφ_eq_pt i)
  exact hx_eq_u.trans <|
    eq_of_majorizedBy_of_sum_comp_eq hφ_sconv hu_anti hy_anti hy_mem huy hsum_uy_eq

/-- **Equality characterization in Karamata's inequality:** if `φ` is strictly convex and
nondecreasing on `(a, b)`, and `x, y : Fin n → ℝ` are nonincreasing tuples in `(a, b)` satisfying
`x₀ ≤ y₀` (when `0 < n`) and `∑_{i ≤ k} x i ≤ ∑_{i ≤ k} y i` for all `k` with `1 ≤ k.1`, then
`∑ i, φ (x i) = ∑ i, φ (y i)` holds if and only if `x = y`. -/
theorem karamata_eq_iff {n : ℕ} {φ : ℝ → ℝ} {a b : ℝ} {x y : Fin n → ℝ}
    (hφ_sconv : StrictConvexOn ℝ (Set.Ioo a b) φ) (hφ_mono : MonotoneOn φ (Set.Ioo a b))
    (hx_mem : ∀ i, x i ∈ Set.Ioo a b) (hy_mem : ∀ i, y i ∈ Set.Ioo a b)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hb : ∀ h0 : 0 < n, x ⟨0, h0⟩ ≤ y ⟨0, h0⟩)
    (hc : ∀ k : Fin n, 1 ≤ k.1 → ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) :
    ∑ i, φ (x i) = ∑ i, φ (y i) ↔ x = y :=
  karamata_eq_iff_of_sum_Iic_le hφ_sconv hφ_mono hx_mem hy_mem hx_anti hy_anti
    (forall_sum_Iic_le_iff.mp ⟨hb, hc⟩)

/-! ### Unsorted two-point (`n = 2`) corollaries and non-vacuity witness -/

private lemma apply_max_add_apply_min (φ : ℝ → ℝ) (p q : ℝ) :
    φ (max p q) + φ (min p q) = φ p + φ q := by
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right hpq, min_eq_left hpq, add_comm]
  · rw [max_eq_left hqp, min_eq_right hqp]

/-- **Two-point Karamata inequality on an open interval:** if `φ` is convex and nondecreasing on
`(a, b)`, and `u₁, u₂, v₁, v₂ ∈ (a, b)` satisfy `max u₁ u₂ ≤ max v₁ v₂` and
`u₁ + u₂ ≤ v₁ + v₂`, then `φ u₁ + φ u₂ ≤ φ v₁ + φ v₂`. -/
theorem karamata_pair_le_Ioo {φ : ℝ → ℝ} {a b : ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ioo a b) φ) (hφ_mono : MonotoneOn φ (Set.Ioo a b))
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo a b) (hu₂ : u₂ ∈ Set.Ioo a b)
    (hv₁ : v₁ ∈ Set.Ioo a b) (hv₂ : v₂ ∈ Set.Ioo a b)
    (hmax : max u₁ u₂ ≤ max v₁ v₂) (hsum : u₁ + u₂ ≤ v₁ + v₂) :
    φ u₁ + φ u₂ ≤ φ v₁ + φ v₂ := by
  set x : Fin 2 → ℝ := ![max u₁ u₂, min u₁ u₂]
  set y : Fin 2 → ℝ := ![max v₁ v₂, min v₁ v₂]
  have hx_mem : ∀ i, x i ∈ Set.Ioo a b := Fin.forall_fin_two.mpr
    ⟨by rcases max_choice u₁ u₂ with h | h <;> simpa only [x, Matrix.cons_val_zero, h],
     by rcases min_choice u₁ u₂ with h | h <;> simpa only [x, Matrix.cons_val_one, h]⟩
  have hy_mem : ∀ i, y i ∈ Set.Ioo a b := Fin.forall_fin_two.mpr
    ⟨by rcases max_choice v₁ v₂ with h | h <;> simpa only [y, Matrix.cons_val_zero, h],
     by rcases min_choice v₁ v₂ with h | h <;> simpa only [y, Matrix.cons_val_one, h]⟩
  have hx_anti : Antitone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy_anti : Antitone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]
  have hb : ∀ h0 : 0 < 2, x ⟨0, h0⟩ ≤ y ⟨0, h0⟩ := fun _ ↦ hmax
  have hc : ∀ k : Fin 2, 1 ≤ k.1 → ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i :=
    Fin.forall_fin_two.mpr ⟨fun hk ↦ by simp at hk, fun _ ↦ by
      rw [show Finset.Iic (1 : Fin 2) = Finset.univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
      simpa only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, max_add_min] using hsum⟩
  have hineq := karamata_inequality hφ_conv hφ_mono hx_mem hy_mem hx_anti hy_anti hb hc
  simpa only [Fin.sum_univ_two, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
    apply_max_add_apply_min] using hineq

/-- **Two-point Karamata inequality on `ℝ`:** if `φ : ℝ → ℝ` is convex on `Set.univ` and monotone,
and `u₁, u₂, v₁, v₂ : ℝ` satisfy `max u₁ u₂ ≤ max v₁ v₂` and `u₁ + u₂ ≤ v₁ + v₂`, then
`φ u₁ + φ u₂ ≤ φ v₁ + φ v₂`. -/
theorem karamata_pair_le {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ)
    {u₁ u₂ v₁ v₂ : ℝ} (hmax : max u₁ u₂ ≤ max v₁ v₂) (hsum : u₁ + u₂ ≤ v₁ + v₂) :
    φ u₁ + φ u₂ ≤ φ v₁ + φ v₂ := by
  set a : ℝ := min (min u₁ u₂) (min v₁ v₂) - 1
  set b : ℝ := max (max u₁ u₂) (max v₁ v₂) + 1
  exact karamata_pair_le_Ioo (hφ_conv.subset (Set.subset_univ _) (convex_Ioo a b))
    (hφ_mono.monotoneOn (Set.Ioo a b))
    ⟨by linarith [min_le_left (min u₁ u₂) (min v₁ v₂), min_le_left u₁ u₂],
      by linarith [le_max_left (max u₁ u₂) (max v₁ v₂), le_max_left u₁ u₂]⟩
    ⟨by linarith [min_le_left (min u₁ u₂) (min v₁ v₂), min_le_right u₁ u₂],
      by linarith [le_max_left (max u₁ u₂) (max v₁ v₂), le_max_right u₁ u₂]⟩
    ⟨by linarith [min_le_right (min u₁ u₂) (min v₁ v₂), min_le_left v₁ v₂],
      by linarith [le_max_right (max u₁ u₂) (max v₁ v₂), le_max_left v₁ v₂]⟩
    ⟨by linarith [min_le_right (min u₁ u₂) (min v₁ v₂), min_le_right v₁ v₂],
      by linarith [le_max_right (max u₁ u₂) (max v₁ v₂), le_max_right v₁ v₂]⟩
    hmax hsum

/-- Concrete `Fin 2` witness demonstrating joint satisfiability and strictness of Karamata's
inequality on `(0, 4)` with `φ t = t ^ 2`, `x = ![2, 3 / 2]`, and `y = ![3, 1]` (where neither
coordinatewise `x ≤ y` nor equal total sums holds). -/
theorem exists_karamata_strict :
    ∃ (φ : ℝ → ℝ) (a b : ℝ) (x y : Fin 2 → ℝ),
      StrictConvexOn ℝ (Set.Ioo a b) φ ∧ MonotoneOn φ (Set.Ioo a b) ∧
      (∀ i, x i ∈ Set.Ioo a b) ∧ (∀ i, y i ∈ Set.Ioo a b) ∧
      Antitone x ∧ Antitone y ∧
      (∀ h0 : 0 < 2, x ⟨0, h0⟩ ≤ y ⟨0, h0⟩) ∧
      (∀ k : Fin 2, 1 ≤ k.1 → ∑ i ∈ Finset.Iic k, x i ≤ ∑ i ∈ Finset.Iic k, y i) ∧
      ¬ x ≤ y ∧ ∑ i, x i < ∑ i, y i ∧ ∑ i, φ (x i) < ∑ i, φ (y i) := by
  refine ⟨fun t ↦ t ^ 2, 0, 4, ![2, 3 / 2], ![3, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ioo 0 4, fun u _ v _ huv r t hr ht hrt ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpos : 0 < r * t * (u - v) ^ 2 :=
      mul_pos (mul_pos hr ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    have hid : (r + t) * (r * u ^ 2 + t * v ^ 2) - (r * u + t * v) ^ 2 = r * t * (u - v) ^ 2 := by
      ring
    rw [hrt, one_mul] at hid; linarith
  · exact fun u hu v _ huv ↦ by nlinarith [hu.1]
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
       Fin.forall_fin_two.mpr ⟨fun h ↦ by simp at h, fun _ ↦ by norm_num⟩⟩
  · exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
       Fin.forall_fin_two.mpr ⟨fun h ↦ by simp at h, fun _ ↦ by norm_num⟩⟩
  · intro _; change (2 : ℝ) ≤ 3; norm_num
  · refine Fin.forall_fin_two.mpr ⟨fun hk ↦ by simp at hk, fun _ ↦ ?_⟩
    rw [show Finset.Iic (1 : Fin 2) = Finset.univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  · intro hle; have h1 : ((3 : ℝ) / 2) ≤ 1 := hle 1; linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Papers.arxiv_2312_12535
