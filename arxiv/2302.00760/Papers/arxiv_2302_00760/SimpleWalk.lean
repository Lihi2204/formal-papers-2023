module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.SimpleWalkMajorization
public import Papers.arxiv_2302_00760.LazyWalk

import PaperLib.Probability.TreeHeatKernel.Boundary
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Main Theorems for Permuted Simple (Non-Lazy) Random Walks

Formalizes Section 1.2 and Section 4 of Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`):

* `Papers.arxiv_2302_00760.sum_toReal_stepDist_simpleStep`: one-step mass identity
  $p'(J) = \frac{1}{d} \sum_{i=1}^d p(K'_i(J))$.
* `Papers.arxiv_2302_00760.topMass_halfQuasiBall_eq_of_isHalfGreedilyArranged`: for any
  half-greedily arranged distribution $p$ on $V_r$ and half-quasi-ball $B \subseteq V_r$,
  $p(B) = p^*(|B|)$.
* `Papers.arxiv_2302_00760.thm_moreCenterWithT_nonlazy`: one-step preservation of
  half-greedy arrangement and majorization under the simple random walk.
* `Papers.arxiv_2302_00760.thm_moreCenterWithT_nonlazy_iter`: inductive parity-preserving
  majorization $p_t \succ q_t$ for all $t \ge 0$.
* `Papers.arxiv_2302_00760.card_ballFinset_le_card_halfBall_succ`: $|B_n| \le |B'_{n+1}|$
  for $d \ge 3$ and $n \ge 0$ (direct bound; see `Errata.lean` regarding the $n = 0$ middle
  expression in line 670 of `permuted-RW-20.tex`).
* `Papers.arxiv_2302_00760.thm_simple`: for $d \ge 3$ and $t \ge 1$, $|Z_t| + 2$ stochastically
  dominates $|S_t|$, $\mathbb{E}|Z_t| \ge \mathbb{E}|S_t| - 2$ for all $t \ge 0$, and almost surely
  $\liminf_{t \to \infty} t^{-1}|Z_t| \ge \frac{d-2}{d}$.

## Source correspondence

* `permuted-RW-20.tex`:
  * `\label{thm:simple}` (lines 218–223, proof lines 668–688): `thm_simple`.
  * `\label{thm:moreCenterWithT-nonlazy}` (lines 235–239, proof lines 651–665):
    `thm_moreCenterWithT_nonlazy`.

## Formalization Notes

* In `permuted-RW-20.tex` line 598, prose writes ``supported on a quasi-ball'' when defining
  half-greedily arranged; lines 231–233 give the intended parity-class definition used here.
* In `permuted-RW-20.tex` line 670, the proof of `thm:simple` writes
  $|B_n| \le 1 + d(d - 1)^n \le |B'_{n+1}|$, which fails at $n = 0$; the direct inequality
  $|B_n| \le |B'_{n+1}|$ holds for all $n \ge 0$ (`card_ballFinset_le_card_halfBall_succ`).
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section SimpleWalkSingleStep

/-- One-step simple random walk mass identity on any finite set `J` in a `d`-regular graph:
`∑ v ∈ J, p'(v) = d⁻¹ ∑ i ∈ Icc 1 d, p(K'_i(J))`. -/
theorem sum_toReal_stepDist_simpleStep {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d)
    (hdeg : ∀ v, 0 < T.degree v) (r : PMF V) (J : Finset V) :
    ∑ v ∈ J, (stepDist (simpleStep T hdeg) r v).toReal =
      ((d : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i J, (r u).toReal := by
  have hop_symm : ∀ {u v : V}, u ∈ openNhd T v ↔ v ∈ openNhd T u := fun {u v} ↦ by
    simp only [mem_openNhd_iff, adj_comm]
  have hstep_v : ∀ v ∈ J, (stepDist (simpleStep T hdeg) r v).toReal =
      (d : ℝ)⁻¹ * ∑ u ∈ openNhdSet T J, if u ∈ openNhd T v then (r u).toReal else 0 := by
    intro v hvJ
    rw [stepDist_apply, ENNReal.tsum_toReal_eq fun u ↦
      ENNReal.mul_ne_top (r.apply_ne_top u) ((simpleStep T hdeg u).apply_ne_top v)]
    have hts : ∑' u : V, (r u * simpleStep T hdeg u v).toReal =
        ∑ u ∈ openNhdSet T J,
          if u ∈ openNhd T v then (r u).toReal * (d : ℝ)⁻¹ else 0 := by
      refine (tsum_eq_sum (s := openNhdSet T J) (f := fun u : V ↦
          (r u * simpleStep T hdeg u v).toReal) fun u huN ↦ ?_).trans
        (Finset.sum_congr rfl fun u _ ↦ ?_)
      · have huv : u ∉ openNhd T v := fun h ↦
          huN ((mem_openNhdSet_iff T).mpr ⟨v, hvJ, (mem_openNhd_iff T).mp h⟩)
        have hvu : v ∉ openNhd T u := fun h ↦ huv (hop_symm.mpr h)
        rw [ENNReal.toReal_mul, simpleStep_apply]; simp [hvu]
      · rw [ENNReal.toReal_mul, simpleStep_apply, hReg u]
        by_cases hvu : u ∈ openNhd T v
        · have huv : v ∈ openNhd T u := hop_symm.mpr hvu
          simp only [hvu, huv, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · have huv : v ∉ openNhd T u := fun h ↦ hvu (hop_symm.mpr h)
          simp only [hvu, huv, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    have hcongr2 : ∀ u ∈ openNhdSet T J,
        (if u ∈ openNhd T v then (r u).toReal * (d : ℝ)⁻¹ else 0) =
          (d : ℝ)⁻¹ * (if u ∈ openNhd T v then (r u).toReal else 0) :=
      fun u _ ↦ by split_ifs <;> ring
    rw [hts, Finset.sum_congr rfl hcongr2, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep_v, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg ((d : ℝ)⁻¹ * ·) ?_
  have hinner : ∀ u ∈ openNhdSet T J,
      (∑ v ∈ J, if u ∈ openNhd T v then (r u).toReal else 0) =
        ∑ i ∈ Finset.Icc 1 d, if u ∈ kPrimeSet T i J then (r u).toReal else 0 := by
    intro u _
    have hcard_le : (openNhd T u ∩ J).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_openNhd_of_regular T hReg u)
    have hleft : (∑ v ∈ J, if u ∈ openNhd T v then (r u).toReal else 0) =
        ((openNhd T u ∩ J).card : ℝ) * (r u).toReal := by
      have hcongr : ∀ v ∈ J, (if u ∈ openNhd T v then (r u).toReal else 0) =
          (if v ∈ openNhd T u ∩ J then (r u).toReal else 0) := fun v hv ↦ by
        simp only [Finset.mem_inter, hop_symm, hv, and_true]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      have hfilt : J.filter (fun v ↦ v ∈ openNhd T u ∩ J) = openNhd T u ∩ J := by
        ext v; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hright : (∑ i ∈ Finset.Icc 1 d, if u ∈ kPrimeSet T i J then (r u).toReal else 0) =
        ((openNhd T u ∩ J).card : ℝ) * (r u).toReal := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 d).filter (fun i ↦ u ∈ kPrimeSet T i J) =
          Finset.Icc 1 (openNhd T u ∩ J).card := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hi1, _⟩, hui⟩ ↦ ⟨hi1, (mem_kPrimeSet_iff T hi1).mp hui⟩,
          fun ⟨hi1, hile⟩ ↦ ⟨⟨hi1, hile.trans hcard_le⟩, (mem_kPrimeSet_iff T hi1).mpr hile⟩⟩
      rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show (openNhd T u ∩ J).card + 1 - 1 = (openNhd T u ∩ J).card by omega]
    exact hleft.trans hright.symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsub : kPrimeSet T i J ⊆ openNhdSet T J := by
    rw [← kPrimeSet_one T J]; exact kPrimeSet_antitone T (Finset.mem_Icc.mp hi).1 J
  rw [← Finset.sum_filter]
  have hfilt : (openNhdSet T J).filter (fun u ↦ u ∈ kPrimeSet T i J) = kPrimeSet T i J := by
    ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hsub hu, hu⟩⟩
  rw [hfilt]

/-- For a half-greedily arranged distribution `p` supported on parity class `V_r` and any
half-quasi-ball `B` of the same parity `r`, `p(B) = p^*(|B|)`. -/
theorem topMass_halfQuasiBall_eq_of_isHalfGreedilyArranged {V : Type*} (T : SimpleGraph V)
    {v₀ : V} {vseq : ℕ ≃ V} {p : PMF V} {r : Fin 2}
    (hsupp : ∀ v : V, v ∉ parityClass T v₀ r → p v = 0)
    (hmono : ∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ r → vseq j ∈ parityClass T v₀ r →
      p (vseq j) ≤ p (vseq i))
    {B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq r B) :
    ∑ v ∈ B, (p v).toReal = topMass p B.card := by
  classical
  refine le_antisymm (sum_toReal_le_topMass p B) ?_
  rw [topMass_def]
  refine csSup_le ⟨∑ v ∈ B, (p v).toReal, B, rfl, rfl⟩ ?_
  rintro _ ⟨J, hJc, rfl⟩
  have hdiff_card : (J \ B).card = (B \ J).card := by
    have h1 : (J \ B).card + (J ∩ B).card = J.card := Finset.card_sdiff_add_card_inter J B
    have h2 : (B \ J).card + (B ∩ J).card = B.card := Finset.card_sdiff_add_card_inter B J
    rw [Finset.inter_comm] at h2; omega
  by_cases hJB_em : (J \ B).card = 0
  · have hsub : J ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hJB_em)
    rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hJc.symm)]
  · have hBJ_ne : (B \ J).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀, hw₀_min⟩ := (B \ J).exists_min_image (fun v ↦ (p v).toReal) hBJ_ne
    have hw₀B : w₀ ∈ B := (Finset.mem_sdiff.mp hw₀).1
    obtain ⟨m, hm⟩ := (isHalfQuasiBall_iff T).mp hB
    rw [hm, Finset.mem_filter, mem_quasiBall_iff] at hw₀B
    have hJ_diff_le : ∀ u ∈ J \ B, (p u).toReal ≤ (p w₀).toReal := fun u hu ↦ by
      have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
      by_cases hup : u ∈ parityClass T v₀ r
      · have hle_m : m ≤ vseq.symm u := by
          rw [hm, Finset.mem_filter, mem_quasiBall_iff] at huB
          by_contra hlt; push Not at hlt
          exact huB ⟨hlt, (mem_parityClass_iff T).mp hup⟩
        have hw₀p : vseq (vseq.symm w₀) ∈ parityClass T v₀ r := by
          rw [Equiv.apply_symm_apply, mem_parityClass_iff]; exact hw₀B.2
        have hup' : vseq (vseq.symm u) ∈ parityClass T v₀ r := by
          rwa [Equiv.apply_symm_apply]
        have hanti := hmono (hw₀B.1.le.trans hle_m) hw₀p hup'
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hanti
        exact ENNReal.toReal_mono (p.apply_ne_top _) hanti
      · rw [hsupp u hup, ENNReal.toReal_zero]; exact ENNReal.toReal_nonneg
    have hsum_diff : ∑ u ∈ J \ B, (p u).toReal ≤ ∑ v ∈ B \ J, (p v).toReal :=
      calc ∑ u ∈ J \ B, (p u).toReal
          ≤ ∑ _u ∈ J \ B, (p w₀).toReal := Finset.sum_le_sum hJ_diff_le
        _ = ((B \ J).card : ℝ) * (p w₀).toReal := by
            rw [Finset.sum_const, nsmul_eq_mul, hdiff_card]
        _ = ∑ _v ∈ B \ J, (p w₀).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B \ J, (p v).toReal := Finset.sum_le_sum hw₀_min
    have hJ_split : ∑ u ∈ J, (p u).toReal =
        ∑ u ∈ J \ B, (p u).toReal + ∑ u ∈ J ∩ B, (p u).toReal := by
      rw [← Finset.sum_union (disjoint_sdiff_inter J B), Finset.sdiff_union_inter]
    have hB_split : ∑ v ∈ B, (p v).toReal =
        ∑ v ∈ B \ J, (p v).toReal + ∑ v ∈ B ∩ J, (p v).toReal := by
      rw [← Finset.sum_union (disjoint_sdiff_inter B J), Finset.sdiff_union_inter]
    rw [hJ_split, hB_split, Finset.inter_comm B J]; linarith

private lemma exists_halfQuasiBall_card {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (vseq : ℕ ≃ V) (p : Fin 2) (s : ℕ) :
    ∃ B : Finset V, IsHalfQuasiBall T v₀ vseq p B ∧ B.card = s := by
  classical
  let H : ℕ → Finset V := fun m ↦ (quasiBall vseq m).filter (fun v ↦ T.dist v₀ v % 2 = p.1)
  have hH0 : (H 0).card = 0 := by simp [H]
  have hH_succ : ∀ m : ℕ, (H (m + 1)).card ≤ (H m).card + 1 := fun m ↦ by
    have hqb : quasiBall vseq (m + 1) = insert (vseq m) (quasiBall vseq m) := by
      ext v; simp only [mem_quasiBall_iff, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr
        (fun heq ↦ Or.inl (by rw [← heq, Equiv.apply_symm_apply])),
        fun h ↦ h.elim (fun heq ↦ by rw [heq, Equiv.symm_apply_apply]; omega)
          (fun hlt ↦ hlt.trans (Nat.lt_succ_self m))⟩
    by_cases hp : T.dist v₀ (vseq m) % 2 = p.1
    · have hsub : H (m + 1) ⊆ insert (vseq m) (H m) := fun v hv ↦ by
        simp only [H, Finset.mem_filter, hqb, Finset.mem_insert] at hv ⊢
        exact hv.1.elim Or.inl (fun hvm ↦ Or.inr ⟨hvm, hv.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have hsub : H (m + 1) ⊆ H m := fun v hv ↦ by
        simp only [H, Finset.mem_filter, hqb, Finset.mem_insert] at hv ⊢
        exact ⟨hv.1.resolve_left (fun heq ↦ hp (heq ▸ hv.2)), hv.2⟩
      exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ 1)
  have hex : ∃ m : ℕ, s ≤ (H m).card := by
    have hlevel_ne : ∀ n : ℕ, (hTree.levelFinset v₀ (2 * n + p.1)).Nonempty := fun n ↦ by
      rw [← Finset.card_pos]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [SimpleGraph.card_treeSphere T hTree hReg v₀ _]
      split_ifs <;> [omega; exact mul_pos (Nat.succ_pos q) (pow_pos (by omega) _)]
    choose f hf using hlevel_ne
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have ha := hTree.mem_levelFinset_iff.mp (hf a)
      have hb := hTree.mem_levelFinset_iff.mp (hf b)
      have heq : 2 * a + p.1 = 2 * b + p.1 := ha.symm.trans ((congrArg (T.dist v₀) hab).trans hb)
      omega
    let S : Finset V := (Finset.range s).image f
    have hSc : S.card = s := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    refine ⟨S.sup vseq.symm + 1, hSc ▸ Finset.card_le_card fun v hv ↦ ?_⟩
    rw [Finset.mem_image] at hv; obtain ⟨a, _, rfl⟩ := hv
    rw [Finset.mem_filter, mem_quasiBall_iff]
    refine ⟨(Finset.le_sup (f := vseq.symm) (Finset.mem_image_of_mem f (by assumption))).trans_lt
      (Nat.lt_succ_self _), ?_⟩
    rw [hTree.mem_levelFinset_iff.mp (hf a)]; omega
  set m := Nat.find hex
  refine ⟨H m, (isHalfQuasiBall_iff T).mpr ⟨m, rfl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hge := Nat.find_spec hex
    rw [show Nat.find hex = 0 from hm0, hH0] at hge
    rw [hm0, hH0]
    omega
  · have hge := Nat.find_spec hex
    have hlt : (H (m - 1)).card < s :=
      Nat.not_le.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
    have hstep := hH_succ (m - 1)
    rw [Nat.sub_add_cancel hm_pos] at hstep
    change s ≤ (H m).card at hge; omega

private lemma abel_sum_fin {M : ℕ} (g : Fin (M + 1) → ℝ) (A : Finset (Fin (M + 1))) :
    ∑ a ∈ A, g a =
      g ⟨M, Nat.lt_succ_self M⟩ * (A.card : ℝ) +
        ∑ r : Fin M, (g r.castSucc - g r.succ) * ((A.filter (fun a ↦ a.1 ≤ r.1)).card : ℝ) := by
  induction M with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hA : A = {⟨0, Nat.one_pos⟩} := Finset.Subset.antisymm
        (fun y _ ↦ Finset.mem_singleton.mpr (Fin.ext (by omega)))
        (Finset.singleton_subset_iff.mpr ((show x = ⟨0, Nat.one_pos⟩ from Fin.ext (by omega)) ▸ hx))
      rw [hA, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
  | succ M ih =>
    let last : Fin (M + 2) := ⟨M + 1, Nat.lt_succ_self _⟩
    let A' : Finset (Fin (M + 1)) := (Finset.univ : Finset (Fin (M + 1))).filter
      fun a ↦ a.castSucc ∈ A
    have hA'_sum : ∑ a ∈ A', g a.castSucc = ∑ a ∈ A.erase last, g a := by
      refine Finset.sum_bij (fun a _ ↦ a.castSucc)
        (fun a ha ↦ Finset.mem_erase.mpr
          ⟨Fin.ne_of_lt a.isLt, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun b hb ↦ by
          obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
          have hblt : b.1 < M + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2)
            fun h ↦ hbne (Fin.ext h)
          exact ⟨⟨b.1, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbA⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hA'_card : A'.card = (A.erase last).card := by
      refine Finset.card_bij (fun a _ ↦ a.castSucc)
        (fun a ha ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_lt a.isLt, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun b hb ↦ by
          obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
          have hblt : b.1 < M + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2)
            fun h ↦ hbne (Fin.ext h)
          exact ⟨⟨b.1, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbA⟩, rfl⟩)
    have hih := ih (g ∘ Fin.castSucc) A'
    dsimp only [Function.comp_def] at hih
    rw [hA'_sum, hA'_card] at hih
    have hfilter_eq : ∀ r : Fin M,
        (A'.filter (fun a ↦ a.1 ≤ r.1)).card = (A.filter (fun a ↦ a.1 ≤ r.1)).card := fun r ↦ by
      refine Finset.card_bij (fun a _ ↦ a.castSucc)
        (fun a ha ↦ by
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨(Finset.mem_filter.mp ha.1).2, ha.2⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun b hb ↦ by
          rw [Finset.mem_filter] at hb
          exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, hb.2⟩, rfl⟩)
    have hfilter_top : (A.filter (fun a : Fin (M + 2) ↦ a.1 ≤ (Fin.last M).1)).card =
        (A.erase last).card := by
      congr 1; ext b
      have hb2 := b.isLt
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_last, last]
      exact ⟨fun ⟨hb, hle⟩ ↦ ⟨by omega, hb⟩, fun ⟨hne, hb⟩ ↦ ⟨hb, by omega⟩⟩
    rw [Fin.sum_univ_castSucc (f := fun r : Fin (M + 1) ↦
        (g r.castSucc - g r.succ) * ((A.filter (fun a ↦ a.1 ≤ r.1)).card : ℝ)),
      hfilter_top]
    have hsum_congr : ∑ r : Fin M,
        (g r.castSucc.castSucc - g r.castSucc.succ) *
          ((A.filter (fun a ↦ a.1 ≤ r.castSucc.1)).card : ℝ) =
        ∑ r : Fin M, ((g ∘ Fin.castSucc) r.castSucc - (g ∘ Fin.castSucc) r.succ) *
          ((A'.filter (fun a ↦ a.1 ≤ r.1)).card : ℝ) :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [Function.comp_def, Fin.castSucc_succ, Fin.val_castSucc]; rw [hfilter_eq r]
    rw [hsum_congr]
    have h_last_cast : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc =
        (Fin.last M).castSucc := rfl
    have h_last_succ : (Fin.last M).succ = last := Fin.ext (by simp [last])
    rw [h_last_succ]
    dsimp only [Function.comp_def]
    by_cases hlast : last ∈ A
    · rw [← Finset.add_sum_erase A g hlast, hih]
      have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨last, hlast⟩
      rw [Finset.card_erase_of_mem hlast, Nat.cast_sub hcard_pos, Nat.cast_one, h_last_cast]
      change g last + _ = _
      ring
    · rw [Finset.erase_eq_of_notMem hlast] at hih ⊢
      rw [hih, h_last_cast]
      ring

/-- **Theorem 1.6** (`thm:moreCenterWithT-nonlazy`, L235–239, proof L651–665): single-step
preservation of half-greedy arrangement (flipping parity from `r` to `r + 1`) and majorization
under the simple (non-lazy) random walk on a locally finite $d$-regular tree ($d \ge 2$). -/
theorem thm_moreCenterWithT_nonlazy_parity {V : Type*} (T : SimpleGraph V)
    [DecidableEq V] [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {r : Fin 2} {p q : PMF V}
    (hsupp : ∀ v : V, v ∉ parityClass T v₀ r → p v = 0)
    (hmono : ∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ r → vseq j ∈ parityClass T v₀ r →
      p (vseq j) ≤ p (vseq i))
    (hmaj : Majorizes p q) :
    (∀ v : V, v ∉ parityClass T v₀ (r + 1) →
      stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p v = 0) ∧
    (∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ (r + 1) →
      vseq j ∈ parityClass T v₀ (r + 1) →
      stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p (vseq j) ≤
        stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p (vseq i)) ∧
    Majorizes (stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p)
      (stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) q) := by
  classical
  have : Infinite V := Infinite.of_injective vseq vseq.injective
  let hdeg := deg_pos_of_regular T (by omega) hReg
  let p' := stepDist (simpleStep T hdeg) p
  let q' := stepDist (simpleStep T hdeg) q
  have hdist_par : ∀ {u v : V}, T.Adj u v →
      (T.dist v₀ v % 2 = (r + 1).1 ↔ T.dist v₀ u % 2 = r.1) := fun {u v} hadj ↦ by
    have hpar_flip : (r + 1).1 = 1 - r.1 := by fin_cases r <;> rfl
    rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hp
    · have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp hc).2; omega
    · have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp hp).2; omega
  have hsupp' : ∀ v : V, v ∉ parityClass T v₀ (r + 1) → p' v = 0 := fun v hv' ↦ by
    rw [mem_parityClass_iff] at hv'
    rw [stepDist_apply, tsum_eq_zero_iff]
    intro u
    by_cases hadj : T.Adj u v
    · have hup : u ∉ parityClass T v₀ r := fun h ↦ by
        rw [mem_parityClass_iff] at h; exact hv' ((hdist_par hadj).mpr h)
      rw [hsupp u hup, zero_mul]
    · have hnv : v ∉ openNhd T u := fun h ↦ hadj ((mem_openNhd_iff T).mp h)
      rw [simpleStep_apply]; simp [hnv]
  have hp'_val : ∀ x : V, (p' x).toReal = (d : ℝ)⁻¹ * ∑ u ∈ openNhd T x, (p u).toReal :=
    fun x ↦ by
      have hsingle := sum_toReal_stepDist_simpleStep T hReg hdeg p {x}
      rw [Finset.sum_singleton] at hsingle
      rw [hsingle]
      refine congrArg ((d : ℝ)⁻¹ * ·) ?_
      have hk1 : kPrimeSet T 1 ({x} : Finset V) = openNhd T x := by
        rw [kPrimeSet_one, openNhdSet_def, Finset.singleton_biUnion]
      have hk_gt : ∀ i ∈ Finset.Icc 1 d, i ≠ 1 → kPrimeSet T i ({x} : Finset V) = ∅ :=
        fun i hi hi1 ↦ Finset.eq_empty_of_forall_notMem fun u hu ↦ by
          have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          rw [mem_kPrimeSet_iff T hi_ge] at hu
          have hle : (openNhd T u ∩ ({x} : Finset V)).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton x)
          omega
      have h1_mem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hrest : ∑ i ∈ (Finset.Icc 1 d).erase 1,
          ∑ u ∈ kPrimeSet T i ({x} : Finset V), (p u).toReal = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hk_gt i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1, Finset.sum_empty]
      rw [← Finset.add_sum_erase _ _ h1_mem, hk1, hrest, add_zero]
  have hmono' : ∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ (r + 1) →
      vseq j ∈ parityClass T v₀ (r + 1) → p' (vseq j) ≤ p' (vseq i) := by
    intro i j hij hi_par hj_par
    rw [← ENNReal.toReal_le_toReal (p'.apply_ne_top _) (p'.apply_ne_top _),
      hp'_val (vseq j), hp'_val (vseq i)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let U : Finset V := openNhd T (vseq i) ∪ openNhd T (vseq j)
    have hU_ne : U.Nonempty := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_openNhd_of_regular T hReg (vseq i)]; omega)
      exact ⟨w, Finset.mem_union_left _ hw⟩
    let N : ℕ := U.sup vseq.symm + 1
    let Idx : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ T.dist v₀ (vseq k) % 2 = r.1)
    have hU_in_Idx : ∀ u ∈ U, vseq.symm u ∈ Idx := fun u hu ↦ by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨(Finset.le_sup (f := vseq.symm) hu).trans_lt (by omega), ?_⟩
      rw [Equiv.apply_symm_apply]
      rcases Finset.mem_union.mp hu with h1 | h2
      · have := (hdist_par ((mem_openNhd_iff T).mp h1).symm).mp ((mem_parityClass_iff T).mp hi_par)
        exact this
      · have := (hdist_par ((mem_openNhd_iff T).mp h2).symm).mp ((mem_parityClass_iff T).mp hj_par)
        exact this
    have hIdx_ne : Idx.Nonempty := let ⟨w, hw⟩ := hU_ne; ⟨vseq.symm w, hU_in_Idx w hw⟩
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hIdx_ne.card_pos.ne'
    let e : Fin (M + 1) ≃o Idx := Idx.orderIsoOfFin hM
    let f : Fin (M + 1) → ℕ := fun a ↦ (e a).1
    have hf_inj : Function.Injective f := fun a b h ↦ e.injective (Subtype.ext h)
    have hf_mono : Monotone f := fun a b hab ↦ e.monotone hab
    let g : Fin (M + 1) → ℝ := fun a ↦ (p (vseq (f a))).toReal
    have hg_anti : Antitone g := fun a b hab ↦ ENNReal.toReal_mono (p.apply_ne_top _)
      (hmono (hf_mono hab) ((mem_parityClass_iff T).mpr (Finset.mem_filter.mp (e a).2).2)
        ((mem_parityClass_iff T).mpr (Finset.mem_filter.mp (e b).2).2))
    let liftSet : Finset V → Finset (Fin (M + 1)) := fun S ↦
      Finset.univ.filter fun a ↦ vseq (f a) ∈ S
    have hlift_sum : ∀ S : Finset V, S ⊆ U → ∑ u ∈ S, (p u).toReal = ∑ a ∈ liftSet S, g a :=
      fun S hSU ↦ (Finset.sum_bij (fun a _ ↦ vseq (f a))
        (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ hf_inj (vseq.injective h))
        (fun u hu ↦ let a := e.symm ⟨vseq.symm u, hU_in_Idx u (hSU hu)⟩
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change vseq (e a).1 ∈ S; simp [a, hu]⟩, by change vseq (e a).1 = u; simp [a]⟩)
        (fun _ _ ↦ rfl)).symm
    have hlift_card : ∀ S : Finset V, S ⊆ U → (liftSet S).card = S.card := fun S hSU ↦
      Finset.card_bij (fun a _ ↦ vseq (f a))
        (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ hf_inj (vseq.injective h))
        (fun u hu ↦ let a := e.symm ⟨vseq.symm u, hU_in_Idx u (hSU hu)⟩
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change vseq (e a).1 ∈ S; simp [a, hu]⟩, by change vseq (e a).1 = u; simp [a]⟩)
    rw [hlift_sum (openNhd T (vseq j)) Finset.subset_union_right,
      hlift_sum (openNhd T (vseq i)) Finset.subset_union_left,
      abel_sum_fin g (liftSet (openNhd T (vseq j))),
      abel_sum_fin g (liftSet (openNhd T (vseq i))),
      hlift_card _ Finset.subset_union_right,
      hlift_card _ Finset.subset_union_left,
      card_openNhd_of_regular T hReg (vseq j),
      card_openNhd_of_regular T hReg (vseq i)]
    refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
    have hdiff_nn : 0 ≤ g k.castSucc - g k.succ :=
      sub_nonneg.mpr (hg_anti (Fin.castSucc_le_succ k))
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hdiff_nn
    let Hk : Finset V := (quasiBall vseq (f k.castSucc + 1)).filter (fun w ↦ T.dist v₀ w % 2 = r.1)
    have hHk_hqb : IsHalfQuasiBall T v₀ vseq r Hk := (isHalfQuasiBall_iff T).mpr ⟨_, rfl⟩
    have hcard_filt : ∀ (x : V), openNhd T x ⊆ U →
        ((liftSet (openNhd T x)).filter (fun a : Fin (M + 1) ↦ a.1 ≤ k.1)).card =
          (openNhd T x ∩ Hk).card := fun x hxU ↦ by
      refine Finset.card_bij (fun a _ ↦ vseq (f a))
        (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ hf_inj (vseq.injective h))
        (fun w hw ↦ ?_)
      · rw [Finset.mem_filter] at ha
        rw [Finset.mem_inter]
        refine ⟨(Finset.mem_filter.mp ha.1).2, Finset.mem_filter.mpr ⟨mem_quasiBall_iff.mpr ?_, ?_⟩⟩
        · rw [Equiv.symm_apply_apply]; exact Nat.lt_succ_of_le (hf_mono ha.2)
        · exact (Finset.mem_filter.mp (e a).2).2
      · rw [Finset.mem_inter, Finset.mem_filter, mem_quasiBall_iff] at hw
        let a := e.symm ⟨vseq.symm w, hU_in_Idx w (hxU hw.1)⟩
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change vseq (e a).1 ∈ openNhd T x; simp [a, hw.1]⟩, ?_⟩,
          by change vseq (e a).1 = w; simp [a]⟩
        by_contra hgt; push Not at hgt
        have hlt : k.castSucc < a := Fin.lt_def.mpr hgt
        have hflt := e.strictMono hlt
        have heq_lt : f k.castSucc < vseq.symm w := by
          simpa [a, f] using Subtype.coe_lt_coe.mpr hflt
        omega
    rw [hcard_filt (vseq j) Finset.subset_union_right,
      hcard_filt (vseq i) Finset.subset_union_left]
    let c := (openNhd T (vseq j) ∩ Hk).card
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · simp only [c] at hc0; rw [hc0]; exact Nat.zero_le _
    · have hvj_mem : vseq j ∈ kPrimeSet T c Hk := (mem_kPrimeSet_iff T hcpos).mpr le_rfl
      have hK_hqb := obs_half_quasi_ball T hTree hd hReg hv hHk_hqb hcpos
      obtain ⟨m', hm'⟩ := (isHalfQuasiBall_iff T).mp hK_hqb
      have hvi_mem : vseq i ∈ kPrimeSet T c Hk := by
        rw [hm', Finset.mem_filter, mem_quasiBall_iff, Equiv.symm_apply_apply]
        rw [hm', Finset.mem_filter, mem_quasiBall_iff, Equiv.symm_apply_apply] at hvj_mem
        exact ⟨lt_of_le_of_lt hij hvj_mem.1, (mem_parityClass_iff T).mp hi_par⟩
      exact (mem_kPrimeSet_iff T hcpos).mp hvi_mem
  refine ⟨hsupp', hmono', ?_⟩
  rw [majorizes_def]
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp
  · obtain ⟨B, hB_hqb, hBc⟩ := exists_halfQuasiBall_card T hTree hd hReg v₀ vseq (r + 1) s
    rw [topMass_def q' s]
    refine csSup_le ⟨∑ v ∈ B, (q' v).toReal, B, hBc, rfl⟩ ?_
    rintro _ ⟨J, hJcard, rfl⟩
    have hcard : B.card = J.card := hBc.trans hJcard.symm
    have h1 : ∑ v ∈ J, (q' v).toReal =
        ((d : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i J, (q u).toReal :=
      sum_toReal_stepDist_simpleStep T hReg hdeg q J
    have h2 : ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i J, (q u).toReal ≤
        ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i J).card :=
      Finset.sum_le_sum fun i _ ↦ sum_toReal_le_topMass q (kPrimeSet T i J)
    have h3 := prop_qstar2 T hTree hd hReg hv hB_hqb hcard q
    have h4 : ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i B).card ≤
        ∑ i ∈ Finset.Icc 1 d, topMass p (kPrimeSet T i B).card :=
      Finset.sum_le_sum fun i _ ↦ (majorizes_def p q).mp hmaj _
    have h5 : ∑ i ∈ Finset.Icc 1 d, topMass p (kPrimeSet T i B).card =
        ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i B, (p u).toReal :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hK_hqb := obs_half_quasi_ball T hTree hd hReg hv hB_hqb (Finset.mem_Icc.mp hi).1
        rw [show r + 1 + 1 = r from by fin_cases r <;> rfl] at hK_hqb
        exact (topMass_halfQuasiBall_eq_of_isHalfGreedilyArranged T hsupp hmono hK_hqb).symm
    have h6 := (sum_toReal_stepDist_simpleStep T hReg hdeg p B).symm
    have h7 : ∑ v ∈ B, (p' v).toReal = topMass p' s := by
      rw [← hBc]
      exact topMass_halfQuasiBall_eq_of_isHalfGreedilyArranged T hsupp' hmono' hB_hqb
    have hinv_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    calc ∑ v ∈ J, (q' v).toReal
        = (d : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i J, (q u).toReal := h1
      _ ≤ (d : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i J).card :=
          mul_le_mul_of_nonneg_left h2 hinv_nn
      _ ≤ (d : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i B).card :=
          mul_le_mul_of_nonneg_left h3 hinv_nn
      _ ≤ (d : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 d, topMass p (kPrimeSet T i B).card :=
          mul_le_mul_of_nonneg_left h4 hinv_nn
      _ = (d : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 d, ∑ u ∈ kPrimeSet T i B, (p u).toReal := by rw [h5]
      _ = ∑ v ∈ B, (p' v).toReal := h6
      _ = topMass p' s := h7

/-- **Theorem 1.6** (`thm:moreCenterWithT-nonlazy`, L235–239): if `p` is half-greedily arranged
and majorizes `q`, then after one step of the non-lazy simple random walk, `p'` is half-greedily
arranged and majorizes `q'`. -/
theorem thm_moreCenterWithT_nonlazy {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p q : PMF V}
    (hp : IsHalfGreedilyArranged T v₀ vseq p) (hmaj : Majorizes p q) :
    IsHalfGreedilyArranged T v₀ vseq
        (stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p) ∧
      Majorizes (stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) p)
        (stepDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) q) := by
  obtain ⟨r, hsupp, hmono⟩ := (isHalfGreedilyArranged_def T v₀ vseq p).mp hp
  obtain ⟨hsupp', hmono', hmaj'⟩ :=
    thm_moreCenterWithT_nonlazy_parity T hTree hd hReg hv hsupp hmono hmaj
  exact ⟨(isHalfGreedilyArranged_def T v₀ vseq _).mpr ⟨r + 1, hsupp', hmono'⟩, hmaj'⟩

private lemma permutePMF_refl' {V : Type*} (p : PMF V) : permutePMF (Equiv.refl V) p = p := by
  ext v; rw [permutePMF_apply]; rfl

/-- Inductive parity-preserving majorization for the simple (non-lazy) random walk: for every
`t : ℕ`, `p_t` is half-greedily arranged on parity class `(t % 2 : Fin 2)` and majorizes `q_t`. -/
theorem thm_moreCenterWithT_nonlazy_iter {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    (π : ℕ → Equiv.Perm V) (t : ℕ) :
    let p_t := permutedDist (simpleStep T (deg_pos_of_regular T (by omega) hReg))
      (fun _ ↦ Equiv.refl V) v₀ t
    let q_t := permutedDist (simpleStep T (deg_pos_of_regular T (by omega) hReg)) π v₀ t
    let r : Fin 2 := ⟨t % 2, Nat.mod_lt t (by decide)⟩
    (∀ v : V, v ∉ parityClass T v₀ r → p_t v = 0) ∧
      (∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ r → vseq j ∈ parityClass T v₀ r →
        p_t (vseq j) ≤ p_t (vseq i)) ∧
      Majorizes p_t q_t := by
  induction t with
  | zero =>
    refine ⟨fun v hv0 ↦ ?_, fun {i j} hij _ _ ↦ ?_, by simp [permutedDist_zero, Majorizes.refl]⟩
    · have hne : v ≠ v₀ := fun h ↦ hv0 (h ▸ (mem_parityClass_iff T).mpr (by simp))
      simp [permutedDist_zero, PMF.pure_apply, hne]
    · rw [permutedDist_zero]
      have hv0 : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
      by_cases hi : vseq i = v₀
      · simp [hi, PMF.pure_apply]; split_ifs <;> norm_num
      · have hi_ne : i ≠ 0 := fun h ↦ hi (h ▸ hv0)
        have hj_ne : j ≠ 0 := by omega
        have hj : vseq j ≠ v₀ := fun h ↦ hj_ne (vseq.injective (h.trans hv0.symm))
        simp [PMF.pure_apply, hj]
  | succ t ih =>
    obtain ⟨hsupp, hmono, hmaj⟩ := ih
    have hstep := thm_moreCenterWithT_nonlazy_parity T hTree hd hReg hv hsupp hmono hmaj
    have hr_eq : (⟨t % 2, Nat.mod_lt t (by decide)⟩ : Fin 2) + 1 =
        ⟨(t + 1) % 2, Nat.mod_lt (t + 1) (by decide)⟩ := by
      ext; change (t % 2 + 1) % 2 = (t + 1) % 2; omega
    rw [hr_eq] at hstep
    rw [permutedDist_succ, permutePMF_refl', permutedDist_succ]
    exact ⟨hstep.1, hstep.2.1, majorizes_permutePMF hstep.2.2 (π (t + 1))⟩

end SimpleWalkSingleStep

section BallAndHalfBallBounds

/-- For `d ≥ 3` and every `n : ℕ`, `|B_n| ≤ |∂B_{n+1}| ≤ |B'_{n+1}|`. -/
theorem card_ballFinset_le_card_sphere_succ {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d)
    (v₀ : V) (n : ℕ) :
    (hTree.ballFinset v₀ n).card ≤ (hTree.levelFinset v₀ (n + 1)).card := by
  classical
  induction n with
  | zero =>
    have hb0 : hTree.ballFinset v₀ 0 = {v₀} := by
      ext v; simp [hTree.mem_ballFinset_iff, vertexLength_def, hTree.connected.dist_eq_zero_iff,
        eq_comm]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [hb0, Finset.card_singleton, SimpleGraph.card_treeSphere T hTree hReg v₀ 1]
    simp
  | succ n ih =>
    have hball_eq : hTree.ballFinset v₀ (n + 1) =
        hTree.ballFinset v₀ n ∪ hTree.levelFinset v₀ (n + 1) := by
      ext v; simp only [Finset.mem_union, hTree.mem_ballFinset_iff, hTree.mem_levelFinset_iff,
        vertexLength_def]; omega
    have hdisj : Disjoint (hTree.ballFinset v₀ n) (hTree.levelFinset v₀ (n + 1)) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        rw [hTree.mem_ballFinset_iff, vertexLength_def] at h1
        rw [hTree.mem_levelFinset_iff] at h2; omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hsp1 := SimpleGraph.card_treeSphere T hTree hReg v₀ (n + 1)
    have hsp2 := SimpleGraph.card_treeSphere T hTree hReg v₀ (n + 2)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hsp1
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show n + 2 - 1 = n + 1 by omega] at hsp2
    have hmul : 2 * (hTree.levelFinset v₀ (n + 1)).card ≤ (hTree.levelFinset v₀ (n + 2)).card := by
      rw [hsp1, hsp2, pow_succ]; nlinarith [show 2 ≤ q by omega]
    rw [hball_eq, Finset.card_union_of_disjoint hdisj]
    change (hTree.ballFinset v₀ n).card + (hTree.levelFinset v₀ (n + 1)).card ≤
      (hTree.levelFinset v₀ (n + 2)).card
    omega

/-- For `d ≥ 3` and every `n : ℕ`, `|B_n| ≤ |B'_{n+1}|` (`thm:simple` proof, L670 direct bound). -/
theorem card_ballFinset_le_card_halfBall_succ {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d)
    (v₀ : V) (n : ℕ) :
    (hTree.ballFinset v₀ n).card ≤ (halfBall T hTree v₀ (n + 1 : ℤ)).card := by
  have hsub : hTree.levelFinset v₀ (n + 1) ⊆ halfBall T hTree v₀ (n + 1 : ℤ) := fun v hv ↦ by
    have hd_eq := hTree.mem_levelFinset_iff.mp hv
    rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, mem_halfBall_nat_iff]
    exact ⟨hd_eq.le, by rw [hd_eq]⟩
  exact (card_ballFinset_le_card_sphere_succ T hTree hd hReg v₀ n).trans (Finset.card_le_card hsub)

private lemma halfBall_card_mono_succ {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (v₀ : V) (n : ℕ) :
    (halfBall T hTree v₀ (n : ℤ)).card ≤ (halfBall T hTree v₀ (n + 1 : ℤ)).card := by
  classical
  have hchild_ne : ∀ v : V, (hTree.childrenFinset v₀ v).Nonempty := fun v ↦ by
    rw [← Finset.card_pos]
    by_cases hv : v = v₀
    · subst v; have hch : hTree.childrenFinset v₀ v₀ = T.neighborFinset v₀ := by
        ext w; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
      rw [hch, T.card_neighborFinset_eq_degree, hReg v₀]; omega
    · have hdeg := (T.card_neighborFinset_eq_degree v).trans (hReg v)
      have hpar : hTree.treeParent v₀ v ∉ hTree.childrenFinset v₀ v := fun hc ↦ by
        have h1 := (hTree.isChild_treeParent hv).vertexLength_eq
        have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq; omega
      have hu : T.neighborFinset v =
          insert (hTree.treeParent v₀ v) (hTree.childrenFinset v₀ v) := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
        exact ⟨fun ha ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ha).elim Or.inr
          fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
          fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hv).symm) IsTree.IsChild.adj⟩
      rw [hu, Finset.card_insert_of_notMem hpar] at hdeg; omega
  let pick : V → V := fun v ↦ (hchild_ne v).choose
  have hpick_child : ∀ v : V, hTree.IsChild v₀ v (pick v) := fun v ↦
    hTree.mem_childrenFinset_iff.mp (hchild_ne v).choose_spec
  refine Finset.card_le_card_of_injOn pick (fun v hv ↦ ?_) fun u _ v _ heq ↦ ?_
  · rw [Finset.mem_coe, mem_halfBall_nat_iff] at hv
    rw [Finset.mem_coe, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      mem_halfBall_nat_iff]
    have hd_eq := (hTree.isChild_iff_adj_and_dist_eq.mp (hpick_child v)).2
    omega
  · exact (hpick_child u).unique_parent (heq ▸ hpick_child v)

private lemma halfBall_isHalfQuasiBall {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (n : ℕ) :
    IsHalfQuasiBall T v₀ vseq ⟨n % 2, Nat.mod_lt n (by decide)⟩
      (halfBall T hTree v₀ (n : ℤ)) := by
  refine isHalfQuasiBall_of_downwardClosed T v₀ vseq _ _
    (fun v hvB ↦ ?_) fun {u v} hvB hu_par huv ↦ ?_
  · rw [mem_halfBall_nat_iff] at hvB; exact hvB.2
  · rw [mem_halfBall_nat_iff] at hvB ⊢
    have hd_le : T.dist v₀ u ≤ T.dist v₀ v := by
      have := (isChildrenPreservingOrder_def T hTree v₀ vseq).mp hv |>.1 huv.le
      simpa using this
    exact ⟨hd_le.trans hvB.1, hu_par⟩

private lemma halfBall_two_succ_subset_ballFinset {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℕ) :
    halfBall T hTree v₀ (n + 1 : ℤ) ⊆ hTree.ballFinset v₀ (n + 2) ∧
      halfBall T hTree v₀ (n + 2 : ℤ) ⊆ hTree.ballFinset v₀ (n + 2) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, mem_halfBall_nat_iff] at hv
    rw [hTree.mem_ballFinset_iff, vertexLength_def]; omega
  · rw [show (n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by push_cast; rfl, mem_halfBall_nat_iff] at hv
    rw [hTree.mem_ballFinset_iff, vertexLength_def]; exact hv.1

end BallAndHalfBallBounds

section SimpleWalkMainTheorem

private lemma simpleWalkMeasure_dist_lt_real {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d) {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    (π : ℕ → Equiv.Perm V) (t n : ℕ) :
    (permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀).real
        {z : ℕ → V | T.dist v₀ (z t) < n} ≤
      (simpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) v₀).real
        {s : ℕ → V | T.dist v₀ (s t) < n + 2} := by
  classical
  have : Infinite V := infinite_of_isTree_regular T hTree (by omega) hReg v₀
  let hdeg := deg_pos_of_regular T (by omega) hReg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let B₀ : Finset V := hTree.ballFinset v₀ (n - 1)
    let B₂ : Finset V := hTree.ballFinset v₀ (n + 1)
    have hB₀_eq : {v : V | T.dist v₀ v < n} = (B₀ : Set V) := by
      ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, B₀, hTree.mem_ballFinset_iff,
        vertexLength_def]; omega
    have hB₂_eq : {v : V | T.dist v₀ v < n + 2} = (B₂ : Set V) := by
      ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, B₂, hTree.mem_ballFinset_iff,
        vertexLength_def]; omega
    have hLHS : (permutedSimpleWalkMeasure T hdeg π v₀).real {z : ℕ → V | T.dist v₀ (z t) < n} =
        ∑ v ∈ B₀, (permutedDist (simpleStep T hdeg) π v₀ t v).toReal := by
      rw [show {z : ℕ → V | T.dist v₀ (z t) < n} = (fun z : ℕ → V ↦ z t) ⁻¹' (B₀ : Set V) from by
          ext z; exact (congrArg (z t ∈ ·) hB₀_eq).to_iff,
        ← map_measureReal_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
        map_eval_permutedSimpleWalkMeasure, measureReal_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ v]
    have hRHS : (simpleWalkMeasure T hdeg v₀).real {s : ℕ → V | T.dist v₀ (s t) < n + 2} =
        ∑ v ∈ B₂,
          (permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t v).toReal := by
      rw [show {s : ℕ → V | T.dist v₀ (s t) < n + 2} =
            (fun s : ℕ → V ↦ s t) ⁻¹' (B₂ : Set V) from by
          ext s; exact (congrArg (s t ∈ ·) hB₂_eq).to_iff,
        ← map_measureReal_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
        map_eval_simpleWalkMeasure, measureReal_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ v]
    rw [hLHS, hRHS]
    let p_t := permutedDist (simpleStep T hdeg) (fun _ ↦ Equiv.refl V) v₀ t
    let q_t := permutedDist (simpleStep T hdeg) π v₀ t
    obtain ⟨hsupp, hmono, hmaj⟩ :=
      thm_moreCenterWithT_nonlazy_iter T hTree (by omega) hReg hv π t
    let r : Fin 2 := ⟨t % 2, Nat.mod_lt t (by decide)⟩
    have h1 : ∑ v ∈ B₀, (q_t v).toReal ≤ topMass q_t B₀.card := sum_toReal_le_topMass q_t B₀
    have h2 : topMass q_t B₀.card ≤ topMass p_t B₀.card := (majorizes_def p_t q_t).mp hmaj _
    have hB0_le : B₀.card ≤ (halfBall T hTree v₀ ((n - 1 : ℕ) + 1 : ℤ)).card :=
      card_ballFinset_le_card_halfBall_succ T hTree hd hReg v₀ (n - 1)
    have h3 : topMass p_t B₀.card ≤ topMass p_t (halfBall T hTree v₀ (n : ℤ)).card := by
      have hn1 : ((n - 1 : ℕ) + 1 : ℤ) = (n : ℤ) := by omega
      rw [hn1] at hB0_le
      exact topMass_mono p_t hB0_le
    let H : Finset V := if r = ⟨n % 2, Nat.mod_lt n (by decide)⟩ then
      halfBall T hTree v₀ (n : ℤ) else halfBall T hTree v₀ (n + 1 : ℤ)
    have hH_ge : (halfBall T hTree v₀ (n : ℤ)).card ≤ H.card := by
      dsimp only [H]; split_ifs
      · exact le_rfl
      · exact halfBall_card_mono_succ T hTree (by omega) hReg v₀ n
    have hH_hqb : IsHalfQuasiBall T v₀ vseq r H := by
      dsimp only [H]; split_ifs with hr
      · rw [hr]; exact halfBall_isHalfQuasiBall T hTree hv n
      · have hr_ne : r.1 ≠ n % 2 := fun h ↦ hr (Fin.ext h)
        have hne_n : r = ⟨(n + 1) % 2, Nat.mod_lt (n + 1) (by decide)⟩ := by
          apply Fin.ext
          change t % 2 = (n + 1) % 2
          change t % 2 ≠ n % 2 at hr_ne
          omega
        rw [hne_n]
        simpa [Nat.cast_add] using halfBall_isHalfQuasiBall T hTree hv (n + 1)
    have hH_sub : H ⊆ B₂ := by
      have hsub2 := halfBall_two_succ_subset_ballFinset T hTree v₀ (n - 1)
      have hn1 : ((n - 1 : ℕ) + 1 : ℤ) = (n : ℤ) := by omega
      have hn2 : ((n - 1 : ℕ) + 2 : ℤ) = (n + 1 : ℤ) := by omega
      have hn3 : (n - 1) + 2 = n + 1 := by omega
      rw [hn1, hn2, hn3] at hsub2
      dsimp only [H]; split_ifs <;> [exact hsub2.1; exact hsub2.2]
    have h4 : topMass p_t (halfBall T hTree v₀ (n : ℤ)).card ≤ topMass p_t H.card :=
      topMass_mono p_t hH_ge
    have h5 : topMass p_t H.card = ∑ v ∈ H, (p_t v).toReal :=
      (topMass_halfQuasiBall_eq_of_isHalfGreedilyArranged T hsupp hmono hH_hqb).symm
    have h6 : ∑ v ∈ H, (p_t v).toReal ≤ ∑ v ∈ B₂, (p_t v).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.symm ▸ h6))))

/-- **Theorem 1.5** (`thm:simple`, L218–223): for every $d > 2$, every sequence $(\pi_t)$ of
permutations of $V(\mathbb{T}_d)$, and every $t \ge 1$, $|Z_t| + 2$ stochastically dominates
$|S_t|$. In particular, $\mathbb{E}|Z_t| \ge \mathbb{E}|S_t| - 2$ for all $t \ge 0$, and almost
surely $\liminf_{t \to \infty} t^{-1}|Z_t| \ge \frac{d-2}{d}$. -/
theorem thm_simple {V : Type*} [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d)
    (hReg : T.IsRegularOfDegree d) (π : ℕ → Equiv.Perm V) (v₀ : V) :
    (∀ t : ℕ, 1 ≤ t → ProbabilityTheory.IsStochasticallyDominated
      ((simpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) v₀).map
        (fun s ↦ T.dist v₀ (s t)))
      ((permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀).map
        (fun z ↦ T.dist v₀ (z t) + 2))) ∧
    (∀ t n : ℕ,
      (simpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) v₀).real
          {s : ℕ → V | n ≤ T.dist v₀ (s t)} ≤
        (permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀).real
          {z : ℕ → V | n ≤ T.dist v₀ (z t) + 2}) ∧
    (∀ t : ℕ,
      ∫ s, (T.dist v₀ (s t) : ℝ)
          ∂simpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) v₀ - 2 ≤
        ∫ z, (T.dist v₀ (z t) : ℝ)
          ∂permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᵐ z ∂permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀,
        ∀ᶠ t : ℕ in atTop, ((d : ℝ) - 2) / d - ε ≤ (T.dist v₀ (z t) : ℝ) / t) ∧
    (∀ᵐ z ∂permutedSimpleWalkMeasure T (deg_pos_of_regular T (by omega) hReg) π v₀,
      ((((d : ℝ) - 2) / d : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have : Infinite V := infinite_of_isTree_regular T hTree (by omega) hReg v₀
  obtain ⟨vseq, hv⟩ := exists_childrenPreservingOrder T (by omega) hTree hReg v₀
  have : IsProbabilityMeasure (simpleWalkMeasure T hdeg v₀) := by
    rw [simpleWalkMeasure_def]; infer_instance
  have : IsProbabilityMeasure (permutedSimpleWalkMeasure T hdeg π v₀) := by
    rw [permutedSimpleWalkMeasure_def]; infer_instance
  have hreal : ∀ t n : ℕ,
      (simpleWalkMeasure T hdeg v₀).real {s : ℕ → V | n ≤ T.dist v₀ (s t)} ≤
        (permutedSimpleWalkMeasure T hdeg π v₀).real {z : ℕ → V | n ≤ T.dist v₀ (z t) + 2} :=
    fun t n ↦ by
      have hc1 : {s : ℕ → V | n ≤ T.dist v₀ (s t)} = {s : ℕ → V | T.dist v₀ (s t) < n}ᶜ := by
        ext x; simp [not_lt]
      have hc2 : {z : ℕ → V | n ≤ T.dist v₀ (z t) + 2} =
          {z : ℕ → V | T.dist v₀ (z t) + 2 < n}ᶜ := by
        ext z; simp [not_lt]
      have hm1 : MeasurableSet {s : ℕ → V | T.dist v₀ (s t) < n} :=
        measurableSet_lt
          ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v)).comp (measurable_pi_apply t))
          measurable_const
      have hm2 : MeasurableSet {z : ℕ → V | T.dist v₀ (z t) + 2 < n} :=
        measurableSet_lt
          ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v + 2)).comp
            (measurable_pi_apply t))
          measurable_const
      rw [hc1, hc2, measureReal_compl hm1, measureReal_compl hm2, probReal_univ, probReal_univ]
      rcases (by omega : n ≤ 1 ∨ 2 ≤ n) with hn1 | hn2
      · have hem : {z : ℕ → V | T.dist v₀ (z t) + 2 < n} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; omega
        rw [hem, measureReal_empty]; linarith [measureReal_nonneg (μ := simpleWalkMeasure T hdeg v₀)
          (s := {s : ℕ → V | T.dist v₀ (s t) < n})]
      · have hset : {z : ℕ → V | T.dist v₀ (z t) + 2 < n} =
            {z : ℕ → V | T.dist v₀ (z t) < n - 2} := by
          ext z; simp only [Set.mem_ofPred_eq]; omega
        rw [hset]
        have hlt := simpleWalkMeasure_dist_lt_real T hTree hd hReg hv π t (n - 2)
        rw [show n - 2 + 2 = n by omega] at hlt; linarith
  have hstoch_all : ∀ t : ℕ, ProbabilityTheory.IsStochasticallyDominated
      ((simpleWalkMeasure T hdeg v₀).map (fun s ↦ T.dist v₀ (s t)))
      ((permutedSimpleWalkMeasure T hdeg π v₀).map (fun z ↦ T.dist v₀ (z t) + 2)) :=
    fun t ↦ by
      have hm1 : Measurable (fun s : ℕ → V ↦ T.dist v₀ (s t)) :=
        (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v)).comp (measurable_pi_apply t)
      have hm2 : Measurable (fun z : ℕ → V ↦ T.dist v₀ (z t) + 2) :=
        (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v + 2)).comp
          (measurable_pi_apply t)
      have : IsProbabilityMeasure
          ((simpleWalkMeasure T hdeg v₀).map (fun s ↦ T.dist v₀ (s t))) :=
        ⟨by rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure
          ((permutedSimpleWalkMeasure T hdeg π v₀).map (fun z ↦ T.dist v₀ (z t) + 2)) :=
        ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine isStochasticallyDominated_nat_of_tail_le fun n ↦ ?_
      have hms : MeasurableSet {k : ℕ | n ≤ k} := MeasurableSet.of_discrete
      rw [Measure.map_apply hm1 hms, Measure.map_apply hm2 hms, ← ofReal_measureReal,
        ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hreal t n)
  have hexp : ∀ t : ℕ,
      ∫ s, (T.dist v₀ (s t) : ℝ) ∂simpleWalkMeasure T hdeg v₀ - 2 ≤
        ∫ z, (T.dist v₀ (z t) : ℝ) ∂permutedSimpleWalkMeasure T hdeg π v₀ := fun t ↦ by
    have hfin : ∀ v : V, ∃ S : Finset V, ∀ w : V, w ∉ S → simpleStep T hdeg v w = 0 := fun v ↦
      ⟨openNhd T v, fun w hw ↦ by rw [simpleStep_apply]; simp [hw]⟩
    have hsupp_S := exists_finset_support_permutedDist hfin (fun _ ↦ Equiv.refl V) v₀ t
    have hsupp_Z := exists_finset_support_permutedDist hfin π v₀ t
    have hm1 : Measurable (fun s : ℕ → V ↦ T.dist v₀ (s t)) :=
      (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v)).comp (measurable_pi_apply t)
    have hm2 : Measurable (fun z : ℕ → V ↦ T.dist v₀ (z t) + 2) :=
      (Measurable.of_discrete (α := V) (f := fun v ↦ T.dist v₀ v + 2)).comp (measurable_pi_apply t)
    have hint_S : Integrable (fun k : ℕ ↦ (k : ℝ))
        ((simpleWalkMeasure T hdeg v₀).map (fun s ↦ T.dist v₀ (s t))) := by
      rw [show (simpleWalkMeasure T hdeg v₀).map (fun s ↦ T.dist v₀ (s t)) =
          ((simpleWalkMeasure T hdeg v₀).map (fun s ↦ s t)).map (T.dist v₀) from
        (Measure.map_map (Measurable.of_discrete (α := V) (f := T.dist v₀))
          (measurable_pi_apply t)).symm, map_eval_simpleWalkMeasure]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr (integrable_dist_of_finite_support T v₀ _ hsupp_S)
    have hint_Z0 : Integrable (fun z : ℕ → V ↦ (T.dist v₀ (z t) : ℝ))
        (permutedSimpleWalkMeasure T hdeg π v₀) := by
      have hsub : Integrable (fun v : V ↦ (T.dist v₀ v : ℝ))
          ((permutedSimpleWalkMeasure T hdeg π v₀).map (fun z ↦ z t)) := by
        rw [map_eval_permutedSimpleWalkMeasure]
        exact integrable_dist_of_finite_support T v₀ _ hsupp_Z
      exact (integrable_map_measure
        (Measurable.of_discrete (α := V) (f := fun v : V ↦ (T.dist v₀ v : ℝ))).aestronglyMeasurable
        (measurable_pi_apply t).aemeasurable).mp hsub
    have hint_Z2 : Integrable (fun k : ℕ ↦ (k : ℝ))
        ((permutedSimpleWalkMeasure T hdeg π v₀).map (fun z ↦ T.dist v₀ (z t) + 2)) := by
      refine (integrable_map_measure
        (Measurable.of_discrete (α := ℕ) (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
        hm2.aemeasurable).mpr ?_
      have hadd_f : ((fun k : ℕ ↦ (k : ℝ)) ∘ fun z : ℕ → V ↦ T.dist v₀ (z t) + 2) =
          fun z : ℕ → V ↦ (T.dist v₀ (z t) : ℝ) + (2 : ℝ) := by
        ext z; simp [Nat.cast_add]
      rw [hadd_f]
      exact hint_Z0.add (integrable_const (2 : ℝ))
    have : IsFiniteMeasure ((simpleWalkMeasure T hdeg v₀).map (fun s ↦ T.dist v₀ (s t))) :=
      ⟨by
        rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
    have hle := (hstoch_all t).integral_le_of_monotone Nat.mono_cast Measurable.of_discrete
      hint_S hint_Z2
    rw [integral_map hm1.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_map hm2.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at hle
    have hadd : ∫ z, ((T.dist v₀ (z t) + 2 : ℕ) : ℝ) ∂permutedSimpleWalkMeasure T hdeg π v₀ =
        (∫ z, (T.dist v₀ (z t) : ℝ) ∂permutedSimpleWalkMeasure T hdeg π v₀) + 2 := by
      simp_rw [Nat.cast_add, Nat.cast_ofNat]
      rw [integral_add hint_Z0 (integrable_const (2 : ℝ)), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    linarith
  have hae_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ z ∂permutedSimpleWalkMeasure T hdeg π v₀,
        ∀ᶠ t : ℕ in atTop, ((d : ℝ) - 2) / d - ε ≤ (T.dist v₀ (z t) : ℝ) / t := fun ε hε ↦ by
    obtain ⟨c₀, hc0_pos, hc0_lt, htail⟩ := gammaLazyWalkMeasure_dist_lt_exp_tail T hTree hd hReg
      le_rfl zero_lt_one v₀ (half_pos hε)
    simp_rw [gammaLazyWalkMeasure_zero_eq_simpleWalkMeasure, sub_zero, one_mul] at htail
    let a : ℝ := ((d : ℝ) - 2) / d - ε
    let a' : ℝ := ((d : ℝ) - 2) / d - ε / 2
    let T₀ : ℕ := Nat.ceil (6 / ε) + 1
    let E : ℕ → Set (ℕ → V) := fun t ↦ {z : ℕ → V | (T.dist v₀ (z t) : ℝ) < a * (t : ℝ)}
    have hsum : ∑' t : ℕ, permutedSimpleWalkMeasure T hdeg π v₀ (E t) ≠ ∞ := by
      have hle : ∀ t : ℕ, permutedSimpleWalkMeasure T hdeg π v₀ (E t) ≤
          (if t < T₀ then 1 else 0) + ENNReal.ofReal (c₀ ^ t) := fun t ↦ by
        by_cases ht0 : t < T₀
        · exact (prob_le_one).trans (by simp [ht0])
        · rw [show (if t < T₀ then (1 : ℝ≥0∞) else 0) = 0 from by simp [ht0], zero_add,
            ← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hat : 0 < a * (t : ℝ)
          · have hEq_E : (permutedSimpleWalkMeasure T hdeg π v₀ (E t)).toReal =
                (permutedSimpleWalkMeasure T hdeg π v₀).real
                  {z : ℕ → V | T.dist v₀ (z t) < ⌈a * (t : ℝ)⌉₊} := by
              change (permutedSimpleWalkMeasure T hdeg π v₀).real (E t) = _
              congr 1; ext z; simp [E, Nat.lt_ceil]
            have hcmp := simpleWalkMeasure_dist_lt_real T hTree hd hReg hv π t ⌈a * (t : ℝ)⌉₊
            rw [← hEq_E] at hcmp
            have hceil_lt : (⌈a * (t : ℝ)⌉₊ + 2 : ℝ) ≤ a' * (t : ℝ) := by
              have h1 := Nat.ceil_lt_add_one hat.le
              have ht_r : 6 / ε ≤ (t : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (6 / ε) ≤ t))
              have h3t : 3 ≤ (ε / 2) * (t : ℝ) := by
                have := (div_le_iff₀ hε).mp ht_r; linarith
              dsimp only [a, a']; linarith
            have hsub : {s : ℕ → V | T.dist v₀ (s t) < ⌈a * (t : ℝ)⌉₊ + 2} ⊆
                {s : ℕ → V | (T.dist v₀ (s t) : ℝ) < a' * (t : ℝ)} := fun s hs ↦ by
              have hs' : ((T.dist v₀ (s t) : ℕ) : ℝ) < (⌈a * (t : ℝ)⌉₊ + 2 : ℝ) := by
                exact_mod_cast hs
              exact hs'.trans_le hceil_lt
            exact hcmp.trans ((measureReal_mono hsub).trans (htail t))
          · have hE_em : E t = ∅ := by
              ext z; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              exact le_trans (not_lt.mp hat) (Nat.cast_nonneg _)
            change (permutedSimpleWalkMeasure T hdeg π v₀).real (E t) ≤ c₀ ^ t
            rw [hE_em, measureReal_empty]; exact pow_nonneg hc0_pos.le t
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top T₀,
        ENNReal.ofReal_ne_top (r := ∑' t : ℕ, c₀ ^ t)⟩) ((tsum_le_tsum hle).trans ?_)
      rw [tsum_add]
      refine add_le_add ?_ ?_
      · rw [tsum_eq_sum (s := Finset.range T₀) fun t ht ↦ by simp [Finset.mem_range.not.mp ht]]
        have hcongr : ∑ t ∈ Finset.range T₀, (if t < T₀ then (1 : ℝ≥0∞) else 0) =
            ∑ _t ∈ Finset.range T₀, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · rw [tsum_eq_iSup_sum]
        exact iSup_le fun s ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hc0_pos.le _]
          exact ENNReal.ofReal_le_ofReal
            ((summable_geometric_of_lt_one hc0_pos.le hc0_lt).sum_le_tsum s fun _ _ ↦
              pow_nonneg hc0_pos.le _)
    filter_upwards [ae_eventually_notMem hsum] with z hz
    refine (hz.and (eventually_ge_atTop 1)).mono fun t ⟨hnt, ht1⟩ ↦ ?_
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    simp only [E, Set.mem_ofPred_eq, not_lt] at hnt
    exact (le_div_iff₀ ht_pos).mpr hnt
  have hliminf : ∀ᵐ z ∂permutedSimpleWalkMeasure T hdeg π v₀,
      ((((d : ℝ) - 2) / d : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop := by
    have hall : ∀ᵐ z ∂permutedSimpleWalkMeasure T hdeg π v₀,
        ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
          ((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) ≤ (T.dist v₀ (z t) : ℝ) / t :=
      ae_all_iff.mpr fun k ↦ hae_eps (1 / ((k : ℝ) + 1)) (by positivity)
    filter_upwards [hall] with z hz
    have hle : ∀ k : ℕ, ((((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤
        liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop := fun k ↦
      le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ((hz k).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht)
    by_contra hlt
    obtain ⟨r, hr_eq, hr_lt⟩ : ∃ r : ℝ,
        (liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop) < (r : EReal) ∧
        r < ((d : ℝ) - 2) / d := by
      let L := liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop
      have htop : L < ((((d : ℝ) - 2) / d : ℝ) : EReal) := not_le.mp hlt
      by_cases hbot : L = ⊥
      · refine ⟨((d : ℝ) - 2) / d - 1, ?_, by linarith⟩
        have hL_bot :
            liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop = ⊥ := hbot
        rw [hL_bot]; exact EReal.bot_lt_coe _
      · have hne_top : L ≠ ⊤ := fun ht ↦ by rw [ht] at htop; exact not_top_lt htop
        have hL_coe : (L.toReal : EReal) = L := EReal.coe_toReal hne_top hbot
        have hlt_r : L.toReal < ((d : ℝ) - 2) / d := by
          rw [← EReal.coe_lt_coe_iff, hL_coe]; exact htop
        refine ⟨(L.toReal + ((d : ℝ) - 2) / d) / 2, ?_, by linarith⟩
        calc liminf (fun t : ℕ ↦ ((((T.dist v₀ (z t) : ℝ) / t : ℝ) : EReal))) atTop
            = (L.toReal : EReal) := hL_coe.symm
          _ < (((L.toReal + ((d : ℝ) - 2) / d) / 2 : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr_lt)
    have h1 := hle k
    have h2 : (r : EReal) ≤ ((((d : ℝ) - 2) / d - 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith [hk])
    exact (h2.trans h1).not_gt hr_eq
  exact ⟨fun t _ ↦ hstoch_all t, hreal, hexp, hae_eps, hliminf⟩

end SimpleWalkMainTheorem

end Papers.arxiv_2302_00760
