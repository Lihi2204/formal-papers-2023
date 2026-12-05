module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.KServer231Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case-1 Disproof Witnesses for Section 3.2 and Section 6.2.1 (`arXiv:2310.04236v1`)

Public counterexample theorems (under standard Lean axioms only) documenting two minor repairable
boundary discrepancies in `arXiv:2310.04236v1`:

1. `counterexample_obs_kServer_upper_allZeroInit` (Section 3.2, `arxiv.tex:1041-1044`): under the
   standing initial server configuration `p 0 j = 0`, the literal bound `OPT_k(X) ≤ n / k` fails
   for `k = 2, n = 1, X = ![1]` (`OPT_2(![1]) = 1 > 1 / 2`). The repaired bounds
   `kServerOpt_le_div_of_equidistant_init` (equidistant initial servers) and
   `kServerOpt_le_div_add` (`OPT_k(X) ≤ n / k + (k - 1) / 2` from all-zero start) are proved in
   `KServerDefs.lean`.
2. `counterexample_lem_kServerTwwStep_without_d_le_k` (Section 6.2.1, `arxiv.tex:2109-2111`):
   without the side condition `d ≤ k`, the literal identity `tww(S_d(X, k)) = max(tww(X), d)` fails
   for `d = 2, k = 1, X = ![1 / 2]` (`S_2(X, 1)` has 4 strictly increasing points, so its twin-width
   is `1 ≠ max(1, 2) = 2`). The repaired identity under `d ≤ k` (`pointSetTwinWidth_kServerTwwStep`)
   is proved in `KServer231Lower.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- **Case-1 Disproof (Section 3.2, `arxiv.tex:1041-1044`)**: under the standing initial
configuration `p 0 j = 0`, the literal inequality `OPT_k(X) ≤ n / k` is false for `k = 2`,
`n = 1`, and `X = ![1]`, which satisfies `X i ∈ [0, 1]` and `OPT_2(![1]) = 1 > 1 / 2`. -/
theorem counterexample_obs_kServer_upper_allZeroInit :
    ∃ (k n : ℕ) (X : Fin n → ℝ),
      1 ≤ k ∧ (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      (n : ℝ) / (k : ℝ) < kServerOpt k n X := by
  refine ⟨2, 1, fun _ ↦ (1 : ℝ), by omega, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hge : (1 : ℝ) ≤ kServerOpt 2 1 (fun _ ↦ (1 : ℝ)) := by
    apply le_kServerOpt (by omega) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    intro p hp
    rcases hp.2.2 0 with ⟨j₀, hj₀⟩
    have h0 : p 0 j₀ = 0 := hp.1 j₀
    have hcost : kServerScheduleCost 2 1 p = ∑ j : Fin 2, |p (Fin.succ 0) j - p 0 j| := by
      simp [kServerScheduleCost_def]
    rw [hcost]
    calc (1 : ℝ) = |p (Fin.succ 0) j₀ - p 0 j₀| := by rw [hj₀, h0]; norm_num
      _ ≤ ∑ j : Fin 2, |p (Fin.succ 0) j - p 0 j| :=
          Finset.single_le_sum (f := fun j : Fin 2 ↦ |p (Fin.succ 0) j - p 0 j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
  norm_num at hge ⊢
  linarith

private theorem strictlyIncreasing_twinWidth_eq_one {n : ℕ} (hn : 1 ≤ n) {X : Fin n → ℝ}
    (hX : StrictMono X) : pointSetTwinWidth (seqToPointSet X) = 1 := by
  classical
  have hPne : (seqToPointSet X).Nonempty := by
    rw [← Finset.card_pos, card_seqToPointSet]; omega
  refine le_antisymm ?_ (one_le_pointSetTwinWidth hPne)
  let z0 : Fin n := ⟨0, by omega⟩
  let xv : Fin n → ℝ := fun i ↦ ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hxv : StrictMono xv := fun a b hab ↦ by
    dsimp [xv]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    exact_mod_cast Nat.succ_lt_succ hab
  let pts : Fin n → Point2 := fun i ↦ mkPoint2 (xv i) (X i)
  have hP_eq : seqToPointSet X = Finset.univ.image pts := by
    rw [seqToPointSet_def]
  let prefRect : Fin n → AxisRect := fun k ↦
    ⟨xv z0, xv k, X z0, X k,
      hxv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)),
      hX.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))⟩
  have hpref_zero : prefRect z0 = AxisRect.singleton (pts z0) := by
    ext <;> simp [prefRect, AxisRect.singleton_def, pts]
  have hpref_merge : ∀ (k : ℕ) (hk : k + 1 < n),
      (prefRect ⟨k, by omega⟩).merge (AxisRect.singleton (pts ⟨k + 1, hk⟩)) =
        prefRect ⟨k + 1, hk⟩ := by
    intro k hk
    have hkx : xv ⟨k, by omega⟩ ≤ xv ⟨k + 1, hk⟩ :=
      le_of_lt (hxv (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hky : X ⟨k, by omega⟩ ≤ X ⟨k + 1, hk⟩ :=
      le_of_lt (hX (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have h0x : xv z0 ≤ xv ⟨k + 1, hk⟩ := hxv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h0y : X z0 ≤ X ⟨k + 1, hk⟩ := hX.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    ext <;> simp [prefRect, AxisRect.singleton_def, pts,
      min_eq_left h0x, max_eq_right hkx, min_eq_left h0y, max_eq_right hky]
  let tailSet : ℕ → Finset AxisRect := fun k ↦
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ k < j.val).image
      (fun j ↦ AxisRect.singleton (pts j))
  let fam : Fin (seqToPointSet X).card → Finset AxisRect := fun i ↦
    let k : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt (card_seqToPointSet X)⟩
    insert (prefRect k) (tailSet i.val)
  let hms : MergeSequence (seqToPointSet X) := {
    families := fam
    init := fun hpos ↦ by
      ext R
      simp only [fam, tailSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, hP_eq]
      have h0 : prefRect ⟨0, by have := hpos; rwa [card_seqToPointSet] at this⟩ =
          AxisRect.singleton (pts z0) := hpref_zero
      rw [h0]
      constructor
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact ⟨pts z0, ⟨z0, rfl⟩, rfl⟩
        · exact ⟨pts j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
        · left; congr 1; apply congrArg pts; exact Fin.ext hj0.symm
        · right; exact ⟨j, hjpos, rfl⟩
    step := fun k hk ↦ by
      have hk_n : k + 1 < n := by rwa [card_seqToPointSet] at hk
      refine ⟨prefRect ⟨k, by omega⟩, AxisRect.singleton (pts ⟨k + 1, hk_n⟩), ?_, ?_, ?_, ?_⟩
      · simp [fam]
      · simp only [fam, tailSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨⟨k + 1, hk_n⟩, Nat.lt_succ_self k, rfl⟩
      · intro heq
        have hx := congrArg AxisRect.xMin heq
        simp only [prefRect, AxisRect.singleton_def, pts, xCoord_mkPoint2] at hx
        exact ne_of_lt (hxv (Fin.mk_lt_mk.mpr (Nat.succ_pos k))) hx
      · rw [hpref_merge k hk_n]
        ext R
        simp only [fam, tailSet, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Or.inl rfl
          · right
            refine ⟨⟨Or.inr ⟨j, by omega, rfl⟩, ?_⟩, ?_⟩
            · intro h1
              have hx := congrArg AxisRect.xMin h1
              simp only [prefRect, AxisRect.singleton_def, pts, xCoord_mkPoint2] at hx
              exact ne_of_lt (hxv (Fin.mk_lt_mk.mpr (by omega : 0 < j.val))) hx.symm
            · intro h2
              have hx := congrArg AxisRect.xMin h2
              simp only [AxisRect.singleton_def, pts, xCoord_mkPoint2] at hx
              have hj_eq : j = ⟨k + 1, hk_n⟩ := hxv.injective hx
              have : j.val = k + 1 := congrArg Fin.val hj_eq
              omega
        · rintro (rfl | ⟨⟨rfl | ⟨j, hj, rfl⟩, hne1⟩, hne2⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne1
          · right
            have hj_ne : j.val ≠ k + 1 := fun h ↦ hne2 (by
              congr 1; apply congrArg pts; exact Fin.ext h)
            exact ⟨j, by omega, rfl⟩
    final_card := fun hpos ↦ by
      have hemp : tailSet (n - 1) = ∅ := by
        rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro j _
        have := j.isLt; omega
      simp [fam, card_seqToPointSet, hemp]
  }
  refine pointSetTwinWidth_le hPne (ms := hms) fun i R hR ↦ ?_
  have hhom : ∀ S ∈ fam i, S ≠ R → R.IsHomogeneous S := by
    intro S hS hne
    have hdisj_pair : ∀ (a b : AxisRect), a.xMax < b.xMin → a.yMax < b.yMin →
        a.IsHomogeneous b := fun a b hx hy ↦ ⟨Or.inl hx, Or.inl hy⟩
    have hdisj_sym : ∀ (a b : AxisRect), b.xMax < a.xMin → b.yMax < a.yMin →
        a.IsHomogeneous b := fun a b hx hy ↦ ⟨Or.inr hx, Or.inr hy⟩
    have hR' : R ∈ fam i := hR
    simp only [fam, tailSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hR' hS
    let ki : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt (card_seqToPointSet X)⟩
    rcases hR' with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hS with rfl | ⟨j₂, hj₂, rfl⟩
    · exact absurd rfl hne
    · have hlt : ki < j₂ := Fin.lt_def.mpr hj₂
      exact hdisj_pair _ _
        (by simpa [prefRect, AxisRect.singleton_def, pts] using hxv hlt)
        (by simpa [prefRect, AxisRect.singleton_def, pts] using hX hlt)
    · have hlt : ki < j₁ := Fin.lt_def.mpr hj₁
      exact hdisj_sym _ _
        (by simpa [prefRect, AxisRect.singleton_def, pts] using hxv hlt)
        (by simpa [prefRect, AxisRect.singleton_def, pts] using hX hlt)
    · have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · exact hdisj_pair _ _
          (by simpa [AxisRect.singleton_def, pts] using hxv hlt)
          (by simpa [AxisRect.singleton_def, pts] using hX hlt)
      · exact hdisj_sym _ _
          (by simpa [AxisRect.singleton_def, pts] using hxv hgt)
          (by simpa [AxisRect.singleton_def, pts] using hX hgt)
  rw [redGraph_degree_eq (hms.families i) R hR]
  have hempty : ((hms.families i).filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S hS hbad
    exact hbad.2 (hhom S hS hbad.1)
  rw [hempty, Finset.card_empty]
  exact Nat.one_pos

/-- **Case-1 Disproof (Section 6.2.1, `arxiv.tex:2109-2111`)**: without the hypothesis `d ≤ k`,
the literal equality `tww(S_d(X, k)) = max(tww(X), d)` fails for `d = 2`, `k = 1`, `L = 1`, and
`X = ![1 / 2]`, where `X` is in general position inside `(0, 1)` yet `S_2(X, 1)` is strictly
increasing and has twin-width `1 ≠ max(1, 2) = 2`. -/
theorem counterexample_lem_kServerTwwStep_without_d_le_k :
    ∃ (d k L : ℕ) (X : Fin L → ℝ),
      1 ≤ d ∧ 1 ≤ k ∧ 1 ≤ L ∧ InGeneralPositionSeq X ∧
      (∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) ∧
      pointSetTwinWidth (seqToPointSet (kServerTwwStep d k X)) ≠
        max (pointSetTwinWidth (seqToPointSet X)) d := by
  let X : Fin 1 → ℝ := fun _ ↦ (1 : ℝ) / 2
  refine ⟨2, 1, 1, X, by omega, by omega, by omega,
    fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hmono : StrictMono (kServerTwwStep 2 1 X) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (rw [kServerTwwStep_def]; dsimp only [X]; norm_num)
  have htww : pointSetTwinWidth (seqToPointSet (kServerTwwStep 2 1 X)) = 1 :=
    strictlyIncreasing_twinWidth_eq_one (by omega) hmono
  rw [htww]
  have hle : 2 ≤ max (pointSetTwinWidth (seqToPointSet X)) 2 := le_max_right _ _
  omega

end Papers.arxiv_2310_04236
