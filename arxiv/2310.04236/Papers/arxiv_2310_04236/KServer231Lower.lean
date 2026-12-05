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

public import Papers.arxiv_2310_04236.KServerLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline $k$-Server Twin-Width Construction and Lower Bound

Formalization of the bounded twin-width recursive construction $S_d(X, k)$ and Lemma
`p:k-server-tww-constr` of Berendsohn, Kozma, and Opler (`arXiv:2310.04236v1`, Section 6.2.1):
- Twin-width invariance `pointSetTwinWidth_kServerTwwStep` of the recursive sequence $S_d(X, k)$
  and `pointSetTwinWidth_kServerTwwSeq` for $X^d_t(m)$;
- Lemma `p:k-server-tww-constr` (`kServerScheduleCost_kServerTwwSeq_ge` and
  `kServerOpt_kServerTwwSeq_ge`),
all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Coordinate-Monotone Invariance and Twin-Width Lower Bound for $S_d(X, k)$ -/

/-- If `f : Point2 → Point2` strictly preserves both coordinates on a nonempty point set `P`,
then `P.image f` has the exact same twin-width as `P`. -/
theorem pointSetTwinWidth_image_eq_of_coordMono {P : Finset Point2} (hP : P.Nonempty)
    {f : Point2 → Point2}
    (hfx : ∀ p ∈ P, ∀ q ∈ P, xCoord p < xCoord q ↔ xCoord (f p) < xCoord (f q))
    (hfy : ∀ p ∈ P, ∀ q ∈ P, yCoord p < yCoord q ↔ yCoord (f p) < yCoord (f q)) :
    pointSetTwinWidth (P.image f) = pointSetTwinWidth P := by
  classical
  refine le_antisymm (pointSetTwinWidth_le_of_coordMono hP hfx hfy) ?_
  have hfinj : Set.InjOn f P := by
    intro p hp q hq heq
    by_contra hpq
    have hx_eq : xCoord (f p) = xCoord (f q) := congrArg xCoord heq
    have hy_eq : yCoord (f p) = yCoord (f q) := congrArg yCoord heq
    have hx_p : xCoord p = xCoord q := by
      rcases lt_trichotomy (xCoord p) (xCoord q) with h | h | h
      · exact absurd ((hfx p hp q hq).mp h) (by rw [hx_eq]; exact lt_irrefl _)
      · exact h
      · exact absurd ((hfx q hq p hp).mp h) (by rw [hx_eq]; exact lt_irrefl _)
    have hy_p : yCoord p = yCoord q := by
      rcases lt_trichotomy (yCoord p) (yCoord q) with h | h | h
      · exact absurd ((hfy p hp q hq).mp h) (by rw [hy_eq]; exact lt_irrefl _)
      · exact h
      · exact absurd ((hfy q hq p hp).mp h) (by rw [hy_eq]; exact lt_irrefl _)
    exact hpq (point2_ext hx_p hy_p)
  let g : Point2 → Point2 := fun q ↦
    if h : ∃ p ∈ P, f p = q then h.choose else q
  have hg_apply : ∀ p ∈ P, g (f p) = p := by
    intro p hp
    have hex : ∃ u ∈ P, f u = f p := ⟨p, hp, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hfinj hex.choose_spec.1 hp hex.choose_spec.2
  have himg_eq : (P.image f).image g = P := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hg_apply u hu]
    · intro hp
      exact ⟨f p, ⟨p, hp, rfl⟩, hg_apply p hp⟩
  conv_lhs => rw [← himg_eq]
  refine pointSetTwinWidth_le_of_coordMono (hP.image f) ?_ ?_
  · intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    rw [hg_apply p₁ hp₁, hg_apply p₂ hp₂]
    exact (hfx p₁ hp₁ p₂ hp₂).symm
  · intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    rw [hg_apply p₁ hp₁, hg_apply p₂ hp₂]
    exact (hfy p₁ hp₁ p₂ hp₂).symm

private theorem pointSetTwinWidth_image_negY (P : Finset Point2) :
    pointSetTwinWidth (P.image fun p ↦ mkPoint2 (xCoord p) (- yCoord p)) =
      pointSetTwinWidth P := by
  let sw : Point2 → Point2 := fun p ↦ mkPoint2 (yCoord p) (xCoord p)
  let nx : Point2 → Point2 := fun p ↦ mkPoint2 (- xCoord p) (yCoord p)
  have heq : (P.image fun p ↦ mkPoint2 (xCoord p) (- yCoord p)) =
      ((P.image sw).image nx).image sw := by
    ext q; simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨nx (sw p), ⟨sw p, ⟨p, hp, rfl⟩, rfl⟩, by apply point2_ext <;> simp [sw, nx]⟩
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, by apply point2_ext <;> simp [sw, nx]⟩
  rw [heq, pointSetTwinWidth_image_swap, pointSetTwinWidth_image_negX,
    pointSetTwinWidth_image_swap]

private theorem le_pointSetTwinWidth_kServerTwwStep {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : d ≤ k) (hL : 1 ≤ L) {X : Fin L → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    max (pointSetTwinWidth (seqToPointSet X)) d ≤
      pointSetTwinWidth (seqToPointSet (kServerTwwStep d k X)) := by
  classical
  set S := kServerTwwStep d k X
  set P := seqToPointSet S
  have hP_gp : InGeneralPosition P :=
    inGeneralPosition_seqToPointSet (kServerTwwStep_inGeneralPosition hd hk hX_gp hX)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : (0 : ℝ) < 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  let ptS : Fin (2 * d * k * L) → Point2 := fun idx ↦
    mkPoint2 (((idx.val + 1 : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ)) (S idx)
  refine max_le ?_ ?_
  · let ptX : Fin L → Point2 := fun r ↦
      mkPoint2 (((r.val + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) (X r)
    let f : Point2 → Point2 := fun q ↦
      if h : ∃ r : Fin L, ptX r = q then
        ptS (twwIdx d k L ⟨0, hk⟩ ⟨0, hd⟩ false h.choose)
      else q
    have hf_apply : ∀ r : Fin L,
        f (ptX r) = ptS (twwIdx d k L ⟨0, hk⟩ ⟨0, hd⟩ false r) := by
      intro r
      have hex : ∃ u : Fin L, ptX u = ptX r := ⟨r, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      have hx := congrArg xCoord hex.choose_spec
      have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      simp only [ptX, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hL1), Nat.cast_inj] at hx
      have hreq : hex.choose = r := Fin.ext (by omega)
      rw [hreq]
    have hsub : (seqToPointSet X).image f ⊆ P := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [seqToPointSet_def] at hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      rw [hf_apply r]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hP₀ne : (seqToPointSet X).Nonempty := by
      rw [← Finset.card_pos, card_seqToPointSet]; exact hL
    have hmono : pointSetTwinWidth ((seqToPointSet X).image f) =
        pointSetTwinWidth (seqToPointSet X) := by
      refine pointSetTwinWidth_image_eq_of_coordMono hP₀ne ?_ ?_
      · intro p hp q hq
        rw [seqToPointSet_def] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        change xCoord (ptX r₁) < xCoord (ptX r₂) ↔ xCoord (f (ptX r₁)) < xCoord (f (ptX r₂))
        rw [hf_apply r₁, hf_apply r₂]
        have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
        simp only [ptX, ptS, xCoord_mkPoint2, twwIdx_def, Bool.false_eq_true, ↓reduceIte,
          zero_mul, zero_add, div_lt_div_iff_of_pos_right hL1,
          div_lt_div_iff_of_pos_right hN1, Nat.cast_lt]
      · intro p hp q hq
        rw [seqToPointSet_def] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        change yCoord (ptX r₁) < yCoord (ptX r₂) ↔ yCoord (f (ptX r₁)) < yCoord (f (ptX r₂))
        rw [hf_apply r₁, hf_apply r₂]
        simp only [ptX, ptS, yCoord_mkPoint2, S, kServerTwwStep_apply_false,
          Nat.cast_zero, mul_zero, add_zero, zero_add]
        exact (mul_lt_mul_iff_right₀ hα_pos).symm
    rw [← hmono]
    exact pointSetTwinWidth_le_of_subset hP_gp hsub (hP₀ne.image f)
  · have hmin : d ≤ permTwinWidth (canonicalGridPerm k d) := by
      simpa [Nat.min_eq_right hdk] using min_le_permTwinWidth_canonicalGridPerm hk hd
    refine le_trans hmin ?_
    rw [permTwinWidth_def, ← pointSetTwinWidth_image_negY (permPointSet (canonicalGridPerm k d))]
    let G := (permPointSet (canonicalGridPerm k d)).image fun p ↦ mkPoint2 (xCoord p) (- yCoord p)
    have hGne : G.Nonempty := by
      refine Finset.Nonempty.image ?_ _
      rw [← Finset.card_pos, card_permPointSet]; exact Nat.mul_pos hk hd
    let gPt : Fin k × Fin d → Point2 := fun p ↦
      mkPoint2 (xCoord (canonicalGridPoint p.1 p.2)) (- yCoord (canonicalGridPoint p.1 p.2))
    have hG_eq : G = (Finset.univ : Finset (Fin k × Fin d)).image gPt := by
      dsimp [G]; rw [permPointSet_canonicalGridPerm_eq, Finset.image_image]; rfl
    let g : Point2 → Point2 := fun q ↦
      if h : ∃ p : Fin k × Fin d, gPt p = q then
        ptS (twwIdx d k L h.choose.1 h.choose.2.rev true ⟨0, hL⟩)
      else q
    have hg_apply : ∀ p : Fin k × Fin d,
        g (gPt p) = ptS (twwIdx d k L p.1 p.2.rev true ⟨0, hL⟩) := by
      intro p
      have hex : ∃ u : Fin k × Fin d, gPt u = gPt p := ⟨p, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      have hcg : canonicalGridPoint hex.choose.1 hex.choose.2 = canonicalGridPoint p.1 p.2 := by
        apply point2_ext
        · simpa [gPt] using congrArg xCoord hex.choose_spec
        · have hy := congrArg yCoord hex.choose_spec
          simp only [gPt, yCoord_mkPoint2] at hy; linarith
      rw [canonicalGridPoint_injective hcg]
    have hsubG : G.image g ⊆ P := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hG_eq] at hq₀
      rcases Finset.mem_image.mp hq₀ with ⟨p, _, rfl⟩
      rw [hg_apply p]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hmonoG : pointSetTwinWidth (G.image g) = pointSetTwinWidth G := by
      refine pointSetTwinWidth_image_eq_of_coordMono hGne ?_ ?_
      · intro q₁ hq₁ q₂ hq₂
        rw [hG_eq] at hq₁ hq₂
        rcases Finset.mem_image.mp hq₁ with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, _, rfl⟩
        rw [hg_apply p₁, hg_apply p₂]
        have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
        simp only [gPt, ptS, xCoord_mkPoint2, canonicalGridPoint_xCoord, twwIdx_def, Fin.val_rev,
          ↓reduceIte, add_zero, add_lt_add_iff_right,
          div_lt_div_iff_of_pos_right hN1, Nat.cast_lt]
        have hs1 : d - 1 - p₁.2.val = d - (p₁.2.val + 1) := by omega
        have hs2 : d - 1 - p₂.2.val = d - (p₂.2.val + 1) := by omega
        rw [hs1, hs2]; have : 0 < 2 * L := by omega
        constructor <;> intro h <;> nlinarith
      · intro q₁ hq₁ q₂ hq₂
        rw [hG_eq] at hq₁ hq₂
        rcases Finset.mem_image.mp hq₁ with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, _, rfl⟩
        rw [hg_apply p₁, hg_apply p₂]
        simp only [gPt, ptS, yCoord_mkPoint2, canonicalGridPoint_yCoord, S,
          kServerTwwStep_apply_true, Fin.val_rev]
        have h1_0 : (0 : ℝ) ≤ (p₁.1 : ℝ) := Nat.cast_nonneg _
        have h2_0 : (0 : ℝ) ≤ (p₂.1 : ℝ) := Nat.cast_nonneg _
        have h1_k : (p₁.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p₁.1.isLt
        have h2_k : (p₂.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p₂.1.isLt
        have hcast_j1 : ((d - p₁.2.val.succ : ℕ) : ℝ) = (d : ℝ) - 1 - (p₁.2 : ℝ) := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt p₁.2.isLt), Nat.cast_succ]; ring
        have hcast_j2 : ((d - p₂.2.val.succ : ℕ) : ℝ) = (d : ℝ) - 1 - (p₂.2 : ℝ) := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt p₂.2.isLt), Nat.cast_succ]; ring
        rw [hcast_j1, hcast_j2, mul_lt_mul_iff_right₀ hα_pos]
        constructor
        · intro hy
          have hy' : (p₂.2 : ℝ) * (k : ℝ) + (p₂.1 : ℝ) < (p₁.2 : ℝ) * (k : ℝ) + (p₁.1 : ℝ) := by
            push_cast at hy; linarith
          rcases lt_trichotomy p₂.2.val p₁.2.val with hj | hjeq | hj
          · have hstep : (p₂.2 : ℝ) + 1 ≤ (p₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
            nlinarith
          · have hjeqr : (p₁.2 : ℝ) = (p₂.2 : ℝ) := congrArg Nat.cast hjeq.symm
            rw [hjeqr] at hy' ⊢; linarith
          · have hstep : (p₁.2 : ℝ) + 1 ≤ (p₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
            nlinarith
        · intro hy
          have hlt : 4 * ((d : ℝ) - 1 - (p₁.2 : ℝ)) * (k : ℝ) - (p₁.1 : ℝ) <
              4 * ((d : ℝ) - 1 - (p₂.2 : ℝ)) * (k : ℝ) - (p₂.1 : ℝ) := by linarith
          rcases lt_trichotomy p₁.2.val p₂.2.val with hj | hjeq | hj
          · have hstep : (p₁.2 : ℝ) + 1 ≤ (p₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
            nlinarith
          · have hjeqr : (p₁.2 : ℝ) = (p₂.2 : ℝ) := congrArg Nat.cast hjeq
            rw [hjeqr] at hlt; push_cast; rw [hjeqr]; linarith
          · have hstep : (p₂.2 : ℝ) + 1 ≤ (p₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
            push_cast; nlinarith
    rw [← hmonoG]
    exact pointSetTwinWidth_le_of_subset hP_gp hsubG (hGne.image g)

/-! ### 2. Twin-Width Upper Bound for $S_d(X, k)$ (Two-Phase Merge Chain) -/

private def blkUI {d k : ℕ} (u : Fin (2 * d * k)) : Fin k :=
  ⟨(u.val / 2) / d, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by have := u.isLt; nlinarith))⟩

private def blkUJ {d k : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d * k)) : Fin d :=
  ⟨(u.val / 2) % d, Nat.mod_lt _ hd⟩

private def blkUB {d k : ℕ} (u : Fin (2 * d * k)) : Bool :=
  decide (u.val % 2 = 1)

private theorem blk_twwIdx_val {d k L : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d * k)) (r : Fin L) :
    (twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r).val = u.val * L + r.val := by
  have hb : (if blkUB u then 1 else 0) = u.val % 2 := by
    by_cases h : u.val % 2 = 1
    · simp [blkUB, h]
    · simp [blkUB, h]; omega
  rw [twwIdx_def]
  change (((u.val / 2) / d * d + (u.val / 2) % d) * 2 + (if blkUB u then 1 else 0)) * L + r.val =
    u.val * L + r.val
  rw [hb, Nat.mul_comm ((u.val / 2) / d) d, Nat.div_add_mod (u.val / 2) d,
    Nat.mul_comm (u.val / 2) 2, Nat.div_add_mod u.val 2]

private noncomputable def twwBlkPts {d k L : ℕ} (hd : 1 ≤ d) (X : Fin L → ℝ)
    (u : Fin (2 * d * k)) : Finset Point2 := by
  classical
  exact (Finset.univ : Finset (Fin L)).image fun r ↦
    let idx := twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r
    mkPoint2 (((idx.val + 1 : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ))
      (kServerTwwStep d k X idx)

private theorem twwBlkPts_nonempty {d k L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (X : Fin L → ℝ)
    (u : Fin (2 * d * k)) : (twwBlkPts hd X u).Nonempty := by
  classical
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hL⟩)⟩

private noncomputable def twwBlkRect {d k L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (X : Fin L → ℝ)
    (u : Fin (2 * d * k)) : AxisRect :=
  AxisRect.bbox (twwBlkPts hd X u) (twwBlkPts_nonempty hd hL X u)

private theorem twwBlkPts_xBounds {d k L : ℕ} (hd : 1 ≤ d) (X : Fin L → ℝ)
    (u : Fin (2 * d * k)) {p : Point2} (hp : p ∈ twwBlkPts hd X u) :
    (((u.val * L + 1 : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ)) ≤ xCoord p ∧
    xCoord p ≤ (((u.val * L + L : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ)) := by
  classical
  rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
  have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
  simp only [xCoord_mkPoint2, div_le_div_iff_of_pos_right hN1, Nat.cast_le, blk_twwIdx_val]
  have := r.isLt; omega

private theorem twwBlkRect_xBounds {d k L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (X : Fin L → ℝ)
    (u : Fin (2 * d * k)) :
    (((u.val * L + 1 : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ)) ≤ (twwBlkRect hd hL X u).xMin ∧
    (twwBlkRect hd hL X u).xMax ≤ (((u.val * L + L : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ)) :=
  ⟨(Finset.le_inf'_iff (twwBlkPts_nonempty hd hL X u) xCoord).mpr
      fun _ hp ↦ (twwBlkPts_xBounds hd X u hp).1,
    (Finset.sup'_le_iff (twwBlkPts_nonempty hd hL X u) xCoord).mpr
      fun _ hp ↦ (twwBlkPts_xBounds hd X u hp).2⟩

private theorem twwBlkRect_xMax_lt_xMin {d k L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (X : Fin L → ℝ)
    {u₁ u₂ : Fin (2 * d * k)} (h : u₁.val < u₂.val) :
    (twwBlkRect hd hL X u₁).xMax < (twwBlkRect hd hL X u₂).xMin := by
  have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
  refine lt_of_le_of_lt (twwBlkRect_xBounds hd hL X u₁).2 (lt_of_lt_of_le ?_
    (twwBlkRect_xBounds hd hL X u₂).1)
  rw [div_lt_div_iff_of_pos_right hN1, Nat.cast_lt]; nlinarith

private noncomputable def twwBlkYLo {d k : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d * k)) : ℝ :=
  let α : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
  if blkUB u then α * (4 * (k : ℝ) * (blkUJ hd u : ℝ) + 3 * (k : ℝ) - (blkUI u : ℝ) - 1)
  else α * (4 * (k : ℝ) * (blkUJ hd u : ℝ) + (blkUI u : ℝ))

private noncomputable def twwBlkYHi {d k : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d * k)) : ℝ :=
  let α : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
  if blkUB u then α * (4 * (k : ℝ) * (blkUJ hd u : ℝ) + 3 * (k : ℝ) - (blkUI u : ℝ))
  else α * (4 * (k : ℝ) * (blkUJ hd u : ℝ) + (blkUI u : ℝ) + 1)

private theorem twwBlkRect_yBounds {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (u : Fin (2 * d * k)) :
    twwBlkYLo hd u < (twwBlkRect hd hL X u).yMin ∧
    (twwBlkRect hd hL X u).yMax < twwBlkYHi hd u := by
  classical
  refine ⟨(Finset.lt_inf'_iff (twwBlkPts_nonempty hd hL X u)).mpr fun p hp ↦ ?_,
    (Finset.sup'_lt_iff (twwBlkPts_nonempty hd hL X u)).mpr fun p hp ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    rcases kServerTwwStep_block_bounds hd hk hX (blkUI u) (blkUJ hd u) r with ⟨hY, hZ⟩
    dsimp [twwBlkYLo]; cases blkUB u
    · exact hY.1
    · exact hZ.1
  · rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    rcases kServerTwwStep_block_bounds hd hk hX (blkUI u) (blkUJ hd u) r with ⟨hY, hZ⟩
    dsimp [twwBlkYHi]; cases blkUB u
    · exact hY.2
    · exact hZ.2

private theorem twwBlkY_strip {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (u : Fin (2 * d * k)) :
    (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (blkUJ hd u : ℝ)) ≤ twwBlkYLo hd u ∧
    twwBlkYHi hd u ≤
      (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (blkUJ hd u : ℝ) + 3 * (k : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hi : (blkUI u : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blkUI u).isLt
  have hi0 : (0 : ℝ) ≤ (blkUI u : ℝ) := Nat.cast_nonneg _
  constructor <;> dsimp [twwBlkYLo, twwBlkYHi] <;>
    cases blkUB u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact mul_le_mul_of_nonneg_left (by linarith) hα

private theorem blk_lt_decomp {d k : ℕ} (hd : 1 ≤ d) {u w : Fin (2 * d * k)}
    (huw : u.val < w.val) (hj : blkUJ hd u = blkUJ hd w) :
    (blkUI u).val < (blkUI w).val ∨
      ((blkUI u).val = (blkUI w).val ∧ blkUB u = false ∧ blkUB w = true) := by
  have hu := blk_twwIdx_val hd u (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have hw := blk_twwIdx_val hd w (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  rw [twwIdx_def] at hu hw
  simp only [mul_one, add_zero] at hu hw
  have hjv : (blkUJ hd u).val = (blkUJ hd w).val := congrArg Fin.val hj
  by_cases hlt : (blkUI u).val < (blkUI w).val
  · exact Or.inl hlt
  · right
    have heq : (blkUI u).val = (blkUI w).val := by
      by_contra hne
      have hgt : (blkUI w).val + 1 ≤ (blkUI u).val := by omega
      cases hbu : blkUB u <;> cases hbw : blkUB w <;>
        simp only [hbu, hbw, Bool.false_eq_true, ↓reduceIte] at hu hw <;> nlinarith
    rw [heq, hjv] at hu
    cases hbu : blkUB u <;> cases hbw : blkUB w <;>
      simp only [hbu, hbw, Bool.false_eq_true, ↓reduceIte] at hu hw
    · omega
    · exact ⟨heq, rfl, rfl⟩
    · omega
    · omega

private theorem twwBlkY_disj_of_lt {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {u w : Fin (2 * d * k)}
    (huw : u.val < w.val) (hj : blkUJ hd u = blkUJ hd w) :
    (blkUB u = false → twwBlkYHi hd u ≤ twwBlkYLo hd w) ∧
    (blkUB u = true → twwBlkYHi hd w ≤ twwBlkYLo hd u) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hcmp := blk_lt_decomp hd huw hj
  have hiu : (blkUI u : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blkUI u).isLt
  have hiw : (blkUI w : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blkUI w).isLt
  constructor
  · intro hbu
    dsimp [twwBlkYHi, twwBlkYLo]; rw [hbu, hj]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hbw : blkUB w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcmp with hlt | ⟨_, _, hc⟩
      · have : (blkUI u : ℝ) + 1 ≤ (blkUI w : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact mul_le_mul_of_nonneg_left (by linarith) hα
      · exact absurd hbw (by simp [hc])
    · simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by linarith) hα
  · intro hbu
    have hlt : (blkUI u).val < (blkUI w).val := by
      rcases hcmp with h | ⟨_, hc, _⟩
      · exact h
      · exact absurd hbu (by simp [hc])
    have histep : (blkUI u : ℝ) + 1 ≤ (blkUI w : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    dsimp [twwBlkYHi, twwBlkYLo]; rw [hbu, hj]; simp only [↓reduceIte]
    cases blkUB w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact mul_le_mul_of_nonneg_left (by linarith) hα

private theorem twwBlkRect_hom {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1)
    {u₁ u₂ : Fin (2 * d * k)} (hne : u₁ ≠ u₂) :
    (twwBlkRect hd hL X u₁).IsHomogeneous (twwBlkRect hd hL X u₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Or.inl (twwBlkRect_xMax_lt_xMin hd hL X hlt)
    · exact Or.inr (twwBlkRect_xMax_lt_xMin hd hL X hgt)
  · by_cases hj : blkUJ hd u₁ = blkUJ hd u₂
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rcases twwBlkY_disj_of_lt hd hk hlt hj with ⟨hf, ht⟩
        cases hb : blkUB u₁
        · exact Or.inl (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₁).2
            (le_trans (hf hb) (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₂).1)))
        · exact Or.inr (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₂).2
            (le_trans (ht hb) (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₁).1)))
      · rcases twwBlkY_disj_of_lt hd hk hgt hj.symm with ⟨hf, ht⟩
        cases hb : blkUB u₂
        · exact Or.inr (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₂).2
            (le_trans (hf hb) (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₁).1)))
        · exact Or.inl (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₁).2
            (le_trans (ht hb) (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₂).1)))
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · left
        have hj_step : (blkUJ hd u₁ : ℝ) + 1 ≤ (blkUJ hd u₂ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        refine lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₁).2
          (le_trans (twwBlkY_strip hd hk u₁).2 (le_trans ?_
            (le_trans (twwBlkY_strip hd hk u₂).1
              (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₂).1))))
        exact mul_le_mul_of_nonneg_left (by nlinarith) hα
      · right
        have hj_step : (blkUJ hd u₂ : ℝ) + 1 ≤ (blkUJ hd u₁ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        refine lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u₂).2
          (le_trans (twwBlkY_strip hd hk u₂).2 (le_trans ?_
            (le_trans (twwBlkY_strip hd hk u₁).1
              (le_of_lt (twwBlkRect_yBounds hd hk hL hX u₁).1))))
        exact mul_le_mul_of_nonneg_left (by nlinarith) hα

private theorem twwStep_phase1 {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    MergeChain (max (pointSetTwinWidth (seqToPointSet X)) d)
      ((seqToPointSet (kServerTwwStep d k X)).image AxisRect.singleton)
      ((Finset.univ : Finset (Fin (2 * d * k))).image (twwBlkRect hd hL X)) := by
  classical
  set M := max (pointSetTwinWidth (seqToPointSet X)) d
  have hM : 1 ≤ M := le_trans hd (le_max_right _ _)
  let N := 2 * d * k
  let B : Fin N → AxisRect := twwBlkRect hd hL X
  let blkPts : Fin N → Finset Point2 := twwBlkPts hd X
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : (0 : ℝ) < 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
  let ptS : Fin (2 * d * k * L) → Point2 := fun idx ↦
    mkPoint2 (((idx.val + 1 : ℕ) : ℝ) / ((2 * d * k * L + 1 : ℕ) : ℝ))
      (kServerTwwStep d k X idx)
  have hB_chain : ∀ u : Fin N, MergeChain M ((blkPts u).image AxisRect.singleton) {B u} := by
    intro u
    refine (mergeChain_bbox_of_pointSet (twwBlkPts_nonempty hd hL X u)).mono
      (le_trans ?_ (le_max_left _ _))
    have hPX_ne : (seqToPointSet X).Nonempty := by
      rw [← Finset.card_pos, card_seqToPointSet]; exact hL
    cases hbu : blkUB u
    · let ptX : Fin L → Point2 := fun r ↦
        mkPoint2 (((r.val + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) (X r)
      let f : Point2 → Point2 := fun q ↦
        if h : ∃ r : Fin L, ptX r = q then
          ptS (twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) h.choose)
        else q
      have hf_apply : ∀ r : Fin L,
          f (ptX r) = ptS (twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r) := by
        intro r; have hex : ∃ v : Fin L, ptX v = ptX r := ⟨r, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        have hx := congrArg xCoord hex.choose_spec
        simp only [ptX, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hL1), Nat.cast_inj] at hx
        have hreq : hex.choose = r := Fin.ext (by omega); rw [hreq]
      have himg : (seqToPointSet X).image f = blkPts u := by
        ext q; simp only [seqToPointSet_def, blkPts, twwBlkPts, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, (hf_apply r).symm⟩
        · rintro ⟨r, rfl⟩; exact ⟨ptX r, ⟨r, rfl⟩, hf_apply r⟩
      change pointSetTwinWidth (blkPts u) ≤ _
      rw [← himg]
      refine pointSetTwinWidth_le_of_coordMono hPX_ne ?_ ?_
      · intro p hp q hq
        rw [seqToPointSet_def] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        change xCoord (ptX r₁) < xCoord (ptX r₂) ↔ xCoord (f (ptX r₁)) < xCoord (f (ptX r₂))
        rw [hf_apply r₁, hf_apply r₂]
        simp only [ptX, ptS, xCoord_mkPoint2, div_lt_div_iff_of_pos_right hL1,
          div_lt_div_iff_of_pos_right hN1, Nat.cast_lt, blk_twwIdx_val]; omega
      · intro p hp q hq
        rw [seqToPointSet_def] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        change yCoord (ptX r₁) < yCoord (ptX r₂) ↔ yCoord (f (ptX r₁)) < yCoord (f (ptX r₂))
        rw [hf_apply r₁, hf_apply r₂]
        simp only [ptX, ptS, yCoord_mkPoint2, hbu, kServerTwwStep_apply_false]
        rw [mul_lt_mul_iff_right₀ hα_pos]; constructor <;> intro h <;> linarith
    · rw [← pointSetTwinWidth_image_negY (seqToPointSet X)]
      let ptXneg : Fin L → Point2 := fun r ↦
        mkPoint2 (((r.val + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) (- X r)
      have hPXneg_eq : ((seqToPointSet X).image fun p ↦ mkPoint2 (xCoord p) (- yCoord p)) =
          (Finset.univ : Finset (Fin L)).image ptXneg := by
        ext q; simp only [seqToPointSet_def, Finset.mem_image, Finset.mem_univ, true_and, ptXneg]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
        · rintro ⟨r, rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩
      let f : Point2 → Point2 := fun q ↦
        if h : ∃ r : Fin L, ptXneg r = q then
          ptS (twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) h.choose)
        else q
      have hf_apply : ∀ r : Fin L,
          f (ptXneg r) = ptS (twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r) := by
        intro r; have hex : ∃ v : Fin L, ptXneg v = ptXneg r := ⟨r, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        have hx := congrArg xCoord hex.choose_spec
        simp only [ptXneg, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hL1), Nat.cast_inj] at hx
        have hreq : hex.choose = r := Fin.ext (by omega); rw [hreq]
      have himg : ((seqToPointSet X).image fun p ↦ mkPoint2 (xCoord p) (- yCoord p)).image f =
          blkPts u := by
        rw [hPXneg_eq]; ext q
        simp only [blkPts, twwBlkPts, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, (hf_apply r).symm⟩
        · rintro ⟨r, rfl⟩; exact ⟨ptXneg r, ⟨r, rfl⟩, hf_apply r⟩
      change pointSetTwinWidth (blkPts u) ≤ _
      rw [← himg]
      refine pointSetTwinWidth_le_of_coordMono (hPX_ne.image _) ?_ ?_
      · intro p hp q hq
        rw [hPXneg_eq] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        rw [hf_apply r₁, hf_apply r₂]
        simp only [ptXneg, ptS, xCoord_mkPoint2, div_lt_div_iff_of_pos_right hL1,
          div_lt_div_iff_of_pos_right hN1, Nat.cast_lt, blk_twwIdx_val]; omega
      · intro p hp q hq
        rw [hPXneg_eq] at hp hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        rw [hf_apply r₁, hf_apply r₂]
        simp only [ptXneg, ptS, yCoord_mkPoint2, hbu, kServerTwwStep_apply_true]
        rw [mul_lt_mul_iff_right₀ hα_pos]; constructor <;> intro h <;> linarith
  let fam1 : ℕ → Finset AxisRect := fun m ↦
    ((Finset.univ.filter fun u : Fin N ↦ u.val < m).image B) ∪
      ((Finset.univ.filter fun u : Fin N ↦ m ≤ u.val).biUnion fun u ↦
        (blkPts u).image AxisRect.singleton)
  have hdeg_fam1 : ∀ (m : ℕ) (T : AxisRect) (hT : T ∈ fam1 m),
      (redGraph (fam1 m)).degree ⟨T, hT⟩ < M := by
    intro m T hT
    rw [redGraph_degree_eq]
    rcases Finset.mem_union.mp hT with hT1 | hT2
    · rcases Finset.mem_image.mp hT1 with ⟨u₁, hu₁, rfl⟩
      have h1 : u₁.val < m := (Finset.mem_filter.mp hu₁).2
      have hemp : ((fam1 m).filter fun U ↦ U ≠ B u₁ ∧ ¬ (B u₁).IsHomogeneous U) = ∅ := by
        ext U; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        intro hU hUne
        rcases Finset.mem_union.mp hU with hU1 | hU2
        · rcases Finset.mem_image.mp hU1 with ⟨u₂, _, rfl⟩
          exact twwBlkRect_hom hd hk hL hX fun h ↦ hUne (congrArg B h.symm)
        · rcases Finset.mem_biUnion.mp hU2 with ⟨u₂, hu₂, hUs⟩
          have h2 : m ≤ u₂.val := (Finset.mem_filter.mp hu₂).2
          rcases Finset.mem_image.mp hUs with ⟨p, hp, rfl⟩
          have hne : u₁ ≠ u₂ := Fin.ne_of_val_ne (by omega)
          exact AxisRect.isHomogeneous_of_subrect (AxisRect.subrect_refl (B u₁))
            (AxisRect.singleton_le_bbox hp) (twwBlkRect_hom hd hk hL hX hne)
      rw [hemp, Finset.card_empty]; exact hM
    · rcases Finset.mem_biUnion.mp hT2 with ⟨u₁, hu₁, hTs⟩
      have h1 : m ≤ u₁.val := (Finset.mem_filter.mp hu₁).2
      rcases Finset.mem_image.mp hTs with ⟨p₁, hp₁, rfl⟩
      rcases hB_chain u₁ with ⟨_, fam_c, h0_c, _, _, hwide_c⟩
      have hT_c : AxisRect.singleton p₁ ∈ fam_c 0 := by
        rw [h0_c]; exact Finset.mem_image_of_mem _ hp₁
      have hdeg_c := hwide_c 0 (AxisRect.singleton p₁) hT_c
      rw [redGraph_degree_eq, h0_c] at hdeg_c
      refine lt_of_le_of_lt (Finset.card_le_card fun U hU ↦ ?_) hdeg_c
      rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
      refine Finset.mem_filter.mpr ⟨?_, hUne, hUnh⟩
      rcases Finset.mem_union.mp hUm with hU1 | hU2
      · rcases Finset.mem_image.mp hU1 with ⟨u₂, hu₂, rfl⟩
        have h2 : u₂.val < m := (Finset.mem_filter.mp hu₂).2
        have hne : u₁ ≠ u₂ := Fin.ne_of_val_ne (by omega)
        exact absurd (AxisRect.isHomogeneous_of_subrect (AxisRect.singleton_le_bbox hp₁)
          (AxisRect.subrect_refl (B u₂)) (twwBlkRect_hom hd hk hL hX hne)) hUnh
      · rcases Finset.mem_biUnion.mp hU2 with ⟨u₂, _, hUs⟩
        rcases Finset.mem_image.mp hUs with ⟨p₂, hp₂, rfl⟩
        by_cases hu12 : u₁ = u₂
        · subst hu12; exact Finset.mem_image_of_mem _ hp₂
        · exact absurd (AxisRect.isHomogeneous_of_subrect (AxisRect.singleton_le_bbox hp₁)
            (AxisRect.singleton_le_bbox hp₂) (twwBlkRect_hom hd hk hL hX hu12)) hUnh
  have h0 : (seqToPointSet (kServerTwwStep d k X)).image AxisRect.singleton = fam1 0 := by
    ext R
    simp only [fam1, seqToPointSet_def, Finset.mem_image, Finset.mem_univ, true_and,
      Nat.not_lt_zero, Finset.filter_false, Finset.image_empty, Finset.empty_union,
      Finset.mem_biUnion, Nat.zero_le, Finset.filter_true, blkPts, twwBlkPts]
    constructor
    · rintro ⟨_, ⟨idx, rfl⟩, rfl⟩
      rcases twwIdx_surjective idx with ⟨i, j, b, r, rfl⟩
      let u : Fin N := ⟨(i.val * d + j.val) * 2 + if b then 1 else 0, by
        have := i.isLt; have := j.isLt; dsimp [N]; split_ifs <;> nlinarith⟩
      have hu_eq : twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r = twwIdx d k L i j b r := by
        ext; rw [blk_twwIdx_val, twwIdx_def]
      exact ⟨u, _, ⟨r, rfl⟩, by rw [hu_eq]⟩
    · rintro ⟨u, _, ⟨r, rfl⟩, rfl⟩
      exact ⟨_, ⟨twwIdx d k L (blkUI u) (blkUJ hd u) (blkUB u) r, rfl⟩, rfl⟩
  have hN : fam1 N = Finset.univ.image B := by
    ext R; simp only [fam1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro (⟨u, _, rfl⟩ | ⟨u, hu, _⟩)
      · exact ⟨u, rfl⟩
      · exact absurd hu (not_le_of_gt u.isLt)
    · rintro ⟨u, rfl⟩; exact Or.inl ⟨u, u.isLt, rfl⟩
  have hind : ∀ m ≤ N, MergeChain M (fam1 0) (fam1 m) := by
    intro m; induction m with
    | zero => intro _; exact MergeChain.refl (hdeg_fam1 0)
    | succ m ihm =>
      intro hm
      refine (ihm (by omega)).trans ?_
      let u₀ : Fin N := ⟨m, by omega⟩
      let ℱ_rest : Finset AxisRect :=
        ((Finset.univ.filter fun u : Fin N ↦ u.val < m).image B) ∪
          ((Finset.univ.filter fun u : Fin N ↦ m + 1 ≤ u.val).biUnion fun u ↦
            (blkPts u).image AxisRect.singleton)
      have hfam_m : fam1 m = ((blkPts u₀).image AxisRect.singleton) ∪ ℱ_rest := by
        ext R; simp only [fam1, ℱ_rest, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hR⟩)
          · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
          · by_cases hum : u.val = m
            · have hu_eq : u = u₀ := Fin.ext hum; subst hu_eq; exact Or.inl hR
            · exact Or.inr (Or.inr ⟨u, by omega, hR⟩)
        · rintro (hR | ⟨u, hu, rfl⟩ | ⟨u, hu, hR⟩)
          · exact Or.inr ⟨u₀, le_rfl, hR⟩
          · exact Or.inl ⟨u, hu, rfl⟩
          · exact Or.inr ⟨u, by omega, hR⟩
      have hfam_m1 : fam1 (m + 1) = ({B u₀} : Finset AxisRect) ∪ ℱ_rest := by
        ext R; simp only [fam1, ℱ_rest, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.singleton_union, Finset.mem_insert]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hR⟩)
          · by_cases hum : u.val = m
            · left; exact congrArg B (Fin.ext hum)
            · exact Or.inr (Or.inl ⟨u, by omega, rfl⟩)
          · exact Or.inr (Or.inr ⟨u, hu, hR⟩)
        · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, hR⟩)
          · exact Or.inl ⟨u₀, Nat.lt_succ_self m, rfl⟩
          · exact Or.inl ⟨u, by omega, rfl⟩
          · exact Or.inr ⟨u, hu, hR⟩
      rw [hfam_m, hfam_m1]
      refine MergeChain.union_bounded_left (B₁ := B u₀)
        (fun R hR ↦ by
          rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
          exact AxisRect.singleton_le_bbox hp)
        (fun T hT ↦ by
          rcases Finset.mem_union.mp hT with hT1 | hT2
          · rcases Finset.mem_image.mp hT1 with ⟨u, hu, rfl⟩
            have hult : u.val < m := (Finset.mem_filter.mp hu).2
            have hne : u₀ ≠ u := Fin.ne_of_val_ne (by dsimp [u₀]; omega)
            exact twwBlkRect_hom hd hk hL hX hne
          · rcases Finset.mem_biUnion.mp hT2 with ⟨u, hu, hTs⟩
            have huge : m + 1 ≤ u.val := (Finset.mem_filter.mp hu).2
            rcases Finset.mem_image.mp hTs with ⟨p, hp, rfl⟩
            have hne : u₀ ≠ u := Fin.ne_of_val_ne (by dsimp [u₀]; omega)
            exact AxisRect.isHomogeneous_of_subrect (AxisRect.subrect_refl (B u₀))
              (AxisRect.singleton_le_bbox hp) (twwBlkRect_hom hd hk hL hX hne))
        (fun T hT ↦ ?_) (hB_chain u₀)
      have hTm : T ∈ fam1 m := by rw [hfam_m]; exact Finset.mem_union_right _ hT
      have hw := hdeg_fam1 m T hTm
      rw [redGraph_degree_eq] at hw ⊢
      refine lt_of_le_of_lt (Finset.card_le_card fun U hU ↦ ?_) hw
      rcases Finset.mem_filter.mp hU with ⟨hU1, hU2⟩
      exact Finset.mem_filter.mpr ⟨by rw [hfam_m]; exact Finset.mem_union_right _ hU1, hU2⟩
  rw [h0, ← hN]; exact hind N le_rfl

private theorem twwStep_phase2 {d k L M : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hdM : d ≤ M) {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Rlast : AxisRect, MergeChain M
      ((Finset.univ : Finset (Fin (2 * d * k))).image (twwBlkRect hd hL X)) {Rlast} := by
  classical
  have hM : 1 ≤ M := le_trans hd hdM
  let N := 2 * d * k
  let B : Fin N → AxisRect := twwBlkRect hd hL X
  let blkPts : Fin N → Finset Point2 := twwBlkPts hd X
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hN1 : (0 : ℝ) < ((2 * d * k * L + 1 : ℕ) : ℝ) := by positivity
  have hN_split : (k - 1) * d * 2 + 2 * d = N := by
    have : (k - 1 + 1) * d * 2 = N := by rw [Nat.sub_add_cancel hk]; dsimp [N]; ring
    nlinarith
  let uLast : Fin d → Fin N := fun j ↦ ⟨(k - 1) * d * 2 + j.val * 2 + 1, by
    have := j.isLt; nlinarith⟩
  have huLast_j : ∀ j : Fin d, blkUJ hd (uLast j) = j := by
    intro j; ext
    have hdiv : ((k - 1) * d * 2 + j.val * 2 + 1) / 2 = (k - 1) * d + j.val := by omega
    change (((k - 1) * d * 2 + j.val * 2 + 1) / 2) % d = j.val
    rw [hdiv, Nat.mul_comm (k - 1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h_top_decomp : ∀ u : Fin N, (k - 1) * d * 2 ≤ u.val →
      u.val / 2 = (k - 1) * d + (blkUJ hd u).val := by
    intro u hge
    have hq2_ge : (k - 1) * d ≤ u.val / 2 := by omega
    have hq2_lt : u.val / 2 < (k - 1 + 1) * d := by
      rw [Nat.sub_add_cancel hk]
      exact Nat.div_lt_of_lt_mul (by have := u.isLt; dsimp [N] at this; nlinarith)
    have hdiv_d : (u.val / 2) / d = k - 1 := Nat.div_eq_of_lt_le hq2_ge hq2_lt
    have := Nat.div_add_mod (u.val / 2) d
    rw [hdiv_d, Nat.mul_comm d (k - 1)] at this; exact this.symm
  let absorbed : ℕ → Fin N → Prop := fun m u ↦
    m ≤ u.val ∨ ((k - 1) * d * 2 ≤ u.val ∧ u.val % 2 = 1)
  have huLast_abs : ∀ m (j : Fin d), absorbed m (uLast j) := fun m j ↦
    Or.inr ⟨by dsimp [uLast]; omega, by dsimp [uLast]; omega⟩
  have h_abs_eq_uLast : ∀ u : Fin N,
      ((k - 1) * d * 2 ≤ u.val ∧ u.val % 2 = 1) → u = uLast (blkUJ hd u) := by
    intro u ⟨hge, hodd⟩; ext; have := h_top_decomp u hge; dsimp [uLast]; omega
  let rowPts : ℕ → Fin d → Finset Point2 := fun m j ↦
    (Finset.univ.filter fun u : Fin N ↦ absorbed m u ∧ blkUJ hd u = j).biUnion blkPts
  have hrow_ne : ∀ m (j : Fin d), (rowPts m j).Nonempty := by
    intro m j
    rcases twwBlkPts_nonempty hd hL X (uLast j) with ⟨p, hp⟩
    exact ⟨p, Finset.mem_biUnion.mpr ⟨uLast j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huLast_abs m j, huLast_j j⟩, hp⟩⟩
  let Srow : ℕ → Fin d → AxisRect := fun m j ↦ AxisRect.bbox (rowPts m j) (hrow_ne m j)
  have hSrow_strip : ∀ m (j : Fin d),
      (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ)) < (Srow m j).yMin ∧
      (Srow m j).yMax <
        (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ) + 3 * (k : ℝ)) := by
    intro m j
    refine ⟨(Finset.lt_inf'_iff (hrow_ne m j)).mpr fun p hp ↦ ?_,
      (Finset.sup'_lt_iff (hrow_ne m j)).mpr fun p hp ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨u, hu, hpb⟩
      have huj : blkUJ hd u = j := (Finset.mem_filter.mp hu).2.2
      exact lt_of_le_of_lt (huj ▸ (twwBlkY_strip hd hk u).1)
        (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u).1 (Finset.inf'_le yCoord hpb))
    · rcases Finset.mem_biUnion.mp hp with ⟨u, hu, hpb⟩
      have huj : blkUJ hd u = j := (Finset.mem_filter.mp hu).2.2
      exact lt_of_le_of_lt (Finset.le_sup' yCoord hpb)
        (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u).2 (huj ▸ (twwBlkY_strip hd hk u).2))
  have hSrow_ydisj : ∀ m {j₁ j₂ : Fin d}, j₁ < j₂ → (Srow m j₁).yMax < (Srow m j₂).yMin := by
    intro m j₁ j₂ hjj
    have hj_step : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjj
    refine lt_trans (hSrow_strip m j₁).2 (lt_of_le_of_lt ?_ (hSrow_strip m j₂).1)
    exact mul_le_mul_of_nonneg_left (by nlinarith) hα
  have hSrow_inj : ∀ m, Function.Injective (Srow m) := fun m j₁ j₂ heq ↦ by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := hSrow_ydisj m hlt; rw [heq] at this; linarith [(Srow m j₂).hy]
    · rfl
    · have := hSrow_ydisj m hgt; rw [← heq] at this; linarith [(Srow m j₁).hy]
  have h_unabs_lt_same_row : ∀ m (u w : Fin N), ¬ absorbed m u → absorbed m w →
      blkUJ hd u = blkUJ hd w → u.val < w.val := by
    intro m u w hu_na hw_a huj
    have hu_lt_m : u.val < m := by
      by_contra h; exact hu_na (Or.inl (Nat.le_of_not_lt h))
    rcases hw_a with hm_le | ⟨hw_ge, hw_odd⟩
    · omega
    · have hw_eq : w = uLast (blkUJ hd w) := h_abs_eq_uLast w ⟨hw_ge, hw_odd⟩
      rw [← huj] at hw_eq
      by_cases hu_ge : (k - 1) * d * 2 ≤ u.val
      · have hu_even : u.val % 2 = 0 := by
          by_contra h; exact hu_na (Or.inr ⟨hu_ge, by omega⟩)
        have := h_top_decomp u hu_ge
        rw [hw_eq]; dsimp [uLast]; omega
      · omega
  have hB_hom_Srow : ∀ m (u : Fin N) (j : Fin d), ¬ absorbed m u →
      (B u).IsHomogeneous (Srow m j) := by
    intro m u j hu_na
    have hu_lt_m : u.val < m := by
      by_contra h; exact hu_na (Or.inl (Nat.le_of_not_lt h))
    refine ⟨?_, ?_⟩
    · by_cases hlt_all : ∀ w : Fin N, absorbed m w → blkUJ hd w = j → u.val < w.val
      · left
        refine lt_of_le_of_lt (twwBlkRect_xBounds hd hL X u).2 ?_
        rw [AxisRect.bbox_xMin, Finset.lt_inf'_iff (hrow_ne m j)]
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpb⟩
        have hwa := (Finset.mem_filter.mp hw).2
        have hlt := hlt_all w hwa.1 hwa.2
        refine lt_of_lt_of_le ?_ (twwBlkPts_xBounds hd X w hpb).1
        rw [div_lt_div_iff_of_pos_right hN1, Nat.cast_lt]; nlinarith
      · right
        push Not at hlt_all
        rcases hlt_all with ⟨w₀, hw₀_a, hw₀_j, hw₀_le⟩
        have hu_ge : (k - 1) * d * 2 ≤ u.val := by
          rcases hw₀_a with hm_le | ⟨hw_ge, _⟩ <;> omega
        have hdecomp := h_top_decomp u hu_ge
        have hj_lt : j.val < (blkUJ hd u).val := by
          by_contra hj_ge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hj_ge) with hjeq | hjlt
          · exact absurd (h_unabs_lt_same_row m u w₀ hu_na hw₀_a
              ((Fin.ext hjeq : blkUJ hd u = j).trans hw₀_j.symm)) (not_lt_of_ge hw₀_le)
          · rcases hw₀_a with hm_le | ⟨hw_ge, hw_odd⟩
            · omega
            · have hw_eq := h_abs_eq_uLast w₀ ⟨hw_ge, hw_odd⟩
              rw [hw₀_j] at hw_eq
              have hwv : w₀.val = (k - 1) * d * 2 + j.val * 2 + 1 := congrArg Fin.val hw_eq
              omega
        have hu_even : u.val % 2 = 0 := by
          by_contra h; exact hu_na (Or.inr ⟨hu_ge, by omega⟩)
        refine lt_of_lt_of_le ?_ (twwBlkRect_xBounds hd hL X u).1
        rw [AxisRect.bbox_xMax, Finset.sup'_lt_iff (hrow_ne m j)]
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpb⟩
        have hwj : blkUJ hd w = j := (Finset.mem_filter.mp hw).2.2
        have hw_le_last : w.val ≤ (k - 1) * d * 2 + j.val * 2 + 1 := by
          have h1 := blk_twwIdx_val hd w (⟨0, Nat.zero_lt_one⟩ : Fin 1)
          rw [twwIdx_def, hwj] at h1; simp only [mul_one, add_zero] at h1
          have hiw : (blkUI w).val ≤ k - 1 := Nat.le_sub_one_of_lt (blkUI w).isLt
          cases hbw : blkUB w <;>
            simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h1 <;> nlinarith
        have hwu : w.val < u.val := by omega
        refine lt_of_le_of_lt (twwBlkPts_xBounds hd X w hpb).2 ?_
        rw [div_lt_div_iff_of_pos_right hN1, Nat.cast_lt]; nlinarith
    · by_cases huj : blkUJ hd u = j
      · cases hbu : blkUB u
        · left
          refine lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX u).2 ?_
          rw [AxisRect.bbox_yMin, Finset.le_inf'_iff (hrow_ne m j)]
          intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpb⟩
          have hwa := (Finset.mem_filter.mp hw).2
          have huw := h_unabs_lt_same_row m u w hu_na hwa.1 (huj.trans hwa.2.symm)
          exact le_trans ((twwBlkY_disj_of_lt hd hk huw (huj.trans hwa.2.symm)).1 hbu)
            (le_of_lt (lt_of_lt_of_le (twwBlkRect_yBounds hd hk hL hX w).1
              (Finset.inf'_le yCoord hpb)))
        · right
          refine lt_of_le_of_lt ?_ (twwBlkRect_yBounds hd hk hL hX u).1
          rw [AxisRect.bbox_yMax, Finset.sup'_le_iff (hrow_ne m j)]
          intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpb⟩
          have hwa := (Finset.mem_filter.mp hw).2
          have huw := h_unabs_lt_same_row m u w hu_na hwa.1 (huj.trans hwa.2.symm)
          exact le_trans (Finset.le_sup' yCoord hpb) (le_trans
            (le_of_lt (twwBlkRect_yBounds hd hk hL hX w).2)
            ((twwBlkY_disj_of_lt hd hk huw (huj.trans hwa.2.symm)).2 hbu))
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huj) with hlt | hgt
        · left
          have hj_step : (blkUJ hd u : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          refine lt_trans (twwBlkRect_yBounds hd hk hL hX u).2
            (lt_of_le_of_lt (le_trans (twwBlkY_strip hd hk u).2 ?_) (hSrow_strip m j).1)
          exact mul_le_mul_of_nonneg_left (by nlinarith) hα
        · right
          have hj_step : (j : ℝ) + 1 ≤ (blkUJ hd u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          refine lt_trans (hSrow_strip m j).2
            (lt_of_le_of_lt (le_trans ?_ (twwBlkY_strip hd hk u).1)
              (twwBlkRect_yBounds hd hk hL hX u).1)
          exact mul_le_mul_of_nonneg_left (by nlinarith) hα
  let fam2 : ℕ → Finset AxisRect := fun m ↦
    (Finset.univ.image (Srow m)) ∪ ((Finset.univ.filter fun u : Fin N ↦ ¬ absorbed m u).image B)
  have hdeg_fam2 : ∀ m (T : AxisRect) (hT : T ∈ fam2 m),
      (redGraph (fam2 m)).degree ⟨T, hT⟩ < M := by
    intro m T hT
    rw [redGraph_degree_eq]
    rcases Finset.mem_union.mp hT with hT1 | hT2
    · rcases Finset.mem_image.mp hT1 with ⟨j, _, rfl⟩
      have hsub : ((fam2 m).filter fun U ↦ U ≠ Srow m j ∧ ¬ (Srow m j).IsHomogeneous U) ⊆
          ((Finset.univ.erase j).image (Srow m)) := by
        intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · rcases Finset.mem_image.mp hU1 with ⟨j', _, rfl⟩
          exact Finset.mem_image.mpr ⟨j', Finset.mem_erase.mpr
            ⟨fun h ↦ hUne (congrArg (Srow m) h), Finset.mem_univ _⟩, rfl⟩
        · rcases Finset.mem_image.mp hU2 with ⟨u, hu, rfl⟩
          exact absurd (AxisRect.isHomogeneous_symm
            (hB_hom_Srow m u j (Finset.mem_filter.mp hu).2)) hUnh
      have hcard_le : (((Finset.univ.erase j).image (Srow m)).card) ≤ d - 1 := by
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans hcard_le) (by omega)
    · rcases Finset.mem_image.mp hT2 with ⟨u, hu, rfl⟩
      have hu_na : ¬ absorbed m u := (Finset.mem_filter.mp hu).2
      have hemp : ((fam2 m).filter fun U ↦ U ≠ B u ∧ ¬ (B u).IsHomogeneous U) = ∅ := by
        ext U; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        intro hU hUne
        rcases Finset.mem_union.mp hU with hU1 | hU2
        · rcases Finset.mem_image.mp hU1 with ⟨j, _, rfl⟩
          exact hB_hom_Srow m u j hu_na
        · rcases Finset.mem_image.mp hU2 with ⟨u', _, rfl⟩
          exact twwBlkRect_hom hd hk hL hX fun h ↦ hUne (congrArg B h.symm)
      rw [hemp, Finset.card_empty]; exact hM
  have hfam2_init : fam2 N = Finset.univ.image B := by
    have hSinit : ∀ j : Fin d, Srow N j = B (uLast j) := by
      intro j
      have hrow_eq : rowPts N j = blkPts (uLast j) := by
        ext p; simp only [rowPts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨ha, huj⟩, hp⟩
          rcases ha with hgeN | hpair
          · exact absurd hgeN (not_le_of_gt u.isLt)
          · have hu_eq := h_abs_eq_uLast u hpair
            rw [huj] at hu_eq; rwa [← hu_eq]
        · intro hp; exact ⟨uLast j, ⟨huLast_abs N j, huLast_j j⟩, hp⟩
      exact AxisRect.bbox_congr hrow_eq (hrow_ne N j) (twwBlkPts_nonempty hd hL X (uLast j))
    ext R; simp only [fam2, hSinit, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨u, _, rfl⟩)
      · exact ⟨uLast j, rfl⟩
      · exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      by_cases ha : absorbed N u
      · left; rcases ha with hgeN | hpair
        · exact absurd hgeN (not_le_of_gt u.isLt)
        · exact ⟨blkUJ hd u, congrArg B (h_abs_eq_uLast u hpair).symm⟩
      · exact Or.inr ⟨u, ha, rfl⟩
  have hstep_down : ∀ (t : ℕ), t ≤ N → MergeChain M (fam2 N) (fam2 (N - t)) := by
    intro t; induction t with
    | zero => intro _; simpa using MergeChain.refl (hdeg_fam2 N)
    | succ t iht =>
      intro ht
      refine (iht (by omega)).trans ?_
      let m := N - (t + 1)
      have hm1 : N - t = m + 1 := by dsimp [m]; omega
      rw [hm1]
      let u_m : Fin N := ⟨m, by dsimp [m]; omega⟩
      by_cases hpre : (k - 1) * d * 2 ≤ m ∧ m % 2 = 1
      · have hsame : fam2 (m + 1) = fam2 m := by
          have habs_iff : ∀ u : Fin N, absorbed (m + 1) u ↔ absorbed m u := fun u ↦ by
            dsimp [absorbed]; constructor
            · exact fun ha ↦ ha.elim (fun h ↦ Or.inl (by omega)) Or.inr
            · rintro (h | h)
              · by_cases heq : u.val = m
                · exact Or.inr (heq ▸ hpre)
                · exact Or.inl (by omega)
              · exact Or.inr h
          have hS_eq : ∀ j : Fin d, Srow (m + 1) j = Srow m j := fun j ↦ by
            refine AxisRect.bbox_congr ?_ (hrow_ne (m + 1) j) (hrow_ne m j)
            ext p; simp only [rowPts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, habs_iff]
          ext R; simp only [fam2, hS_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter, habs_iff]
        rw [← hsame]; exact MergeChain.refl (hdeg_fam2 (m + 1))
      · let j_m : Fin d := blkUJ hd u_m
        have hu_na : ¬ absorbed (m + 1) u_m := by
          rintro (h | h); · dsimp [u_m] at h; omega
          · exact hpre h
        have hrow_step : ∀ j : Fin d,
            rowPts m j = if j = j_m then rowPts (m + 1) j_m ∪ blkPts u_m else rowPts (m + 1) j := by
          intro j; ext p
          simp only [rowPts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hjj
          · subst hjj; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, ⟨ha, huj⟩, hp⟩
              by_cases hum : u.val = m
              · right; have : u = u_m := Fin.ext hum; rwa [← this]
              · exact Or.inl ⟨u, ⟨ha.elim (fun h ↦ Or.inl (by omega)) Or.inr, huj⟩, hp⟩
            · rintro (⟨u, ⟨ha, huj⟩, hp⟩ | hp)
              · exact ⟨u, ⟨ha.elim (fun h ↦ Or.inl (by omega)) Or.inr, huj⟩, hp⟩
              · exact ⟨u_m, ⟨Or.inl le_rfl, rfl⟩, hp⟩
          · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, ⟨ha, huj⟩, hp⟩
              have hum : u.val ≠ m := fun h ↦ hjj (huj.symm.trans (congrArg (blkUJ hd) (Fin.ext h)))
              exact ⟨u, ⟨ha.elim (fun h ↦ Or.inl (by omega)) Or.inr, huj⟩, hp⟩
            · rintro ⟨u, ⟨ha, huj⟩, hp⟩
              exact ⟨u, ⟨ha.elim (fun h ↦ Or.inl (by omega)) Or.inr, huj⟩, hp⟩
        have hSrow_step : ∀ j : Fin d,
            Srow m j = if j = j_m then (Srow (m + 1) j_m).merge (B u_m) else Srow (m + 1) j := by
          intro j; split_ifs with hjj
          · subst hjj
            have hne_u : (rowPts (m + 1) j_m ∪ blkPts u_m).Nonempty :=
              (hrow_ne (m + 1) j_m).mono Finset.subset_union_left
            have h1 : Srow m j_m = AxisRect.bbox (rowPts (m + 1) j_m ∪ blkPts u_m) hne_u :=
              AxisRect.bbox_congr (by simpa using hrow_step j_m) (hrow_ne m j_m) hne_u
            rw [h1, AxisRect.bbox_union (hrow_ne (m + 1) j_m) (twwBlkPts_nonempty hd hL X u_m)]
            rfl
          · exact AxisRect.bbox_congr (by simpa [hjj] using hrow_step j)
              (hrow_ne m j) (hrow_ne (m + 1) j)
        have hne_AB : Srow (m + 1) j_m ≠ B u_m := fun h ↦
          AxisRect.not_isHomogeneous_self (B u_m) (h ▸ hB_hom_Srow (m + 1) u_m j_m hu_na)
        have hnext_eq : fam2 m =
            insert ((Srow (m + 1) j_m).merge (B u_m))
              ((fam2 (m + 1) \ {Srow (m + 1) j_m}) \ {B u_m}) := by
          ext R; simp only [fam2, hSrow_step, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (⟨j, rfl⟩ | ⟨u, hu, rfl⟩)
            · by_cases hjj : j = j_m
              · simp only [hjj, ↓reduceIte, true_or]
              · simp only [hjj, ↓reduceIte]; right
                refine ⟨⟨Or.inl ⟨j, rfl⟩, fun h ↦ hjj (hSrow_inj (m + 1) h)⟩, fun h ↦ ?_⟩
                exact AxisRect.not_isHomogeneous_self (B u_m)
                  (h ▸ hB_hom_Srow (m + 1) u_m j hu_na)
            · right
              have hu1 : ¬ absorbed (m + 1) u := fun h ↦
                hu (h.elim (fun h1 ↦ Or.inl (by omega)) Or.inr)
              have hum : u ≠ u_m := fun h ↦ hu (h ▸ Or.inl le_rfl)
              refine ⟨⟨Or.inr ⟨u, hu1, rfl⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩
              · exact AxisRect.not_isHomogeneous_self (B u)
                  (h.symm ▸ hB_hom_Srow (m + 1) u j_m hu1)
              · have hhom : (B u).IsHomogeneous (B u_m) := twwBlkRect_hom hd hk hL hX hum
                rw [h] at hhom; exact AxisRect.not_isHomogeneous_self _ hhom
          · rintro (rfl | ⟨⟨⟨j, rfl⟩ | ⟨u, hu, rfl⟩, hA⟩, hB⟩)
            · exact Or.inl ⟨j_m, by simp⟩
            · have hjj : j ≠ j_m := fun h ↦ hA (congrArg (Srow (m + 1)) h)
              exact Or.inl ⟨j, by simp [hjj]⟩
            · have hum : u ≠ u_m := fun h ↦ hB (congrArg B h)
              have hu_m : ¬ absorbed m u := by
                rintro (h | h)
                · have hne_m : u.val ≠ m := fun heq ↦ hum (Fin.ext heq)
                  exact hu (Or.inl (by omega))
                · exact hu (Or.inr h)
              exact Or.inr ⟨u, hu_m, rfl⟩
        have hnot_mem : (Srow (m + 1) j_m).merge (B u_m) ∉
            (fam2 (m + 1) \ {Srow (m + 1) j_m}) \ {B u_m} := by
          simp only [fam2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter, Finset.mem_singleton]
          rintro ⟨⟨⟨j, heq⟩ | ⟨u, hu, heq⟩, hne1⟩, hne2⟩
          · by_cases hjj : j = j_m
            · subst hjj; exact hne1 heq.symm
            · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hgt
              · have := hSrow_ydisj (m + 1) hlt; rw [heq, AxisRect.merge_yMax] at this
                linarith [le_max_left (Srow (m + 1) j_m).yMax (B u_m).yMax, (Srow (m + 1) j_m).hy]
              · have := hSrow_ydisj (m + 1) hgt; rw [heq, AxisRect.merge_yMin] at this
                linarith [min_le_left (Srow (m + 1) j_m).yMin (B u_m).yMin, (Srow (m + 1) j_m).hy]
          · by_cases hum : u = u_m
            · subst hum; exact hne2 heq.symm
            · have hle : B u_m ≤ B u := heq.symm ▸ AxisRect.right_le_merge _ _
              exact AxisRect.not_isHomogeneous_self (B u_m)
                (AxisRect.isHomogeneous_of_subrect hle (AxisRect.subrect_refl _)
                  (twwBlkRect_hom hd hk hL hX hum))
        have hA_mem : Srow (m + 1) j_m ∈ fam2 (m + 1) :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j_m))
        have hB_mem : B u_m ∈ fam2 (m + 1) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_na⟩))
        have hcard : (fam2 m).card = (fam2 (m + 1)).card - 1 := by
          rw [hnext_eq, Finset.card_insert_of_notMem hnot_mem,
            Finset.card_sdiff_of_subset (by simp [hB_mem, hne_AB.symm]),
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA_mem)]
          simp only [Finset.card_singleton]
          have h2 : 2 ≤ (fam2 (m + 1)).card :=
            Finset.one_lt_card.mpr ⟨_, hA_mem, _, hB_mem, hne_AB⟩
          omega
        rw [hnext_eq]
        exact MergeChain.single hA_mem hB_mem hne_AB (by rw [← hnext_eq]; exact hcard)
          (hdeg_fam2 (m + 1)) (by rw [← hnext_eq]; exact hdeg_fam2 m)
  have hfam2_end : fam2 0 = Finset.univ.image (Srow 0) := by
    ext R; simp only [fam2, absorbed, Nat.zero_le, true_or, not_true_eq_false, Finset.filter_false,
      Finset.image_empty, Finset.union_empty]
  let Rfin : Fin (d - 1 + 1) → AxisRect := fun j ↦ Srow 0 (j.cast (Nat.sub_add_cancel hd))
  have hRfin_img : Finset.univ.image Rfin = Finset.univ.image (Srow 0) := by
    ext R; simp only [Rfin, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.cast (Nat.sub_add_cancel hd), rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j.cast (Nat.sub_add_cancel hd).symm, by simp⟩
  rcases MergeChain.fold_ordered hM AxisRect.yMin AxisRect.yMax (fun R ↦ R.hy)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (d - 1) Rfin (by omega)
    (fun a b hab ↦ hSrow_ydisj 0 hab) with ⟨Rlast, hphase3⟩
  rw [hRfin_img, ← hfam2_end] at hphase3
  have hsweep := hstep_down N le_rfl
  rw [Nat.sub_self, hfam2_init] at hsweep
  exact ⟨Rlast, hsweep.trans hphase3⟩

/-- Twin-width invariance under one recursive step `S_d(X, k)` (Section 6.2.1): for `1 ≤ d ≤ k`,
`1 ≤ L`, and `X : Fin L → ℝ` in general position inside `(0, 1)`,
`tww(S_d(X, k)) = max(tww(X), d)`. -/
theorem pointSetTwinWidth_kServerTwwStep {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d ≤ k)
    (hL : 1 ≤ L) {X : Fin L → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    pointSetTwinWidth (seqToPointSet (kServerTwwStep d k X)) =
      max (pointSetTwinWidth (seqToPointSet X)) d := by
  refine le_antisymm ?_ (le_pointSetTwinWidth_kServerTwwStep hd hk hdk hL hX_gp hX)
  have hPne : (seqToPointSet (kServerTwwStep d k X)).Nonempty := by
    rw [← Finset.card_pos, card_seqToPointSet]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hk) hL
  rcases twwStep_phase2 hd hk hL (le_max_right (pointSetTwinWidth (seqToPointSet X)) d) hX with
    ⟨Rlast, h2⟩
  exact ((twwStep_phase1 hd hk hL hX).trans h2).to_pointSetTwinWidth hPne

/-! ### 3. Recursive Sequence $X_{d,t,m}$ and Lemma `p:k-server-tww-constr` -/

private theorem seqToPointSet_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (X : Fin n₁ → ℝ) :
    seqToPointSet (fun i : Fin n₂ ↦ X (i.cast h.symm)) = seqToPointSet X := by
  subst h; rfl

/-- The recursive sequence `kServerTwwSeq d t m` has exact twin-width `d` for `1 ≤ d ≤ m`
and `1 ≤ t`. -/
theorem pointSetTwinWidth_kServerTwwSeq {d t m : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hm : 1 ≤ m) (hdm : d ≤ m) :
    pointSetTwinWidth (seqToPointSet (kServerTwwSeq d t m)) = d := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hpow1 : (2 * d * m) ^ 1 = 2 * d * m * (2 * d * m) ^ 0 := by rw [pow_succ, Nat.mul_comm]
    have heq_set : seqToPointSet (kServerTwwSeq d 1 m) =
        seqToPointSet (kServerTwwStep d m (kServerTwwSeq d 0 m)) := by
      rw [kServerTwwSeq_succ_def]
      exact seqToPointSet_cast hpow1.symm _
    rw [heq_set, pointSetTwinWidth_kServerTwwStep hd hm hdm (by simp)
      (kServerTwwSeq_inGeneralPosition hd hm) (kServerTwwSeq_mem_Ioo hd hm)]
    have hP0_ne : (seqToPointSet (kServerTwwSeq d 0 m)).Nonempty := by
      rw [← Finset.card_pos, card_seqToPointSet]; simp
    have hle1 : pointSetTwinWidth (seqToPointSet (kServerTwwSeq d 0 m)) ≤ 1 :=
      pointSetTwinWidth_le_one_of_strictMono hP0_ne
        (fun p hp q hq hx ↦ point2_ext hx (by
          rw [seqToPointSet_def] at hp hq
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
          simp [kServerTwwSeq_zero_def]))
        (fun p hp q hq hx ↦ by
          rw [seqToPointSet_def] at hp hq
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
          have hi : i = 0 := Fin.ext (by have := i.isLt; simp at *; omega)
          have hj : j = 0 := Fin.ext (by have := j.isLt; simp at *; omega)
          subst hi; subst hj; exact absurd rfl (ne_of_lt hx))
    exact Nat.max_eq_right (le_trans hle1 hd)
  | succ t ht iht =>
    have hpow : (2 * d * m) ^ (t + 1) = 2 * d * m * (2 * d * m) ^ t := by
      rw [pow_succ, Nat.mul_comm]
    have heq_set : seqToPointSet (kServerTwwSeq d (t + 1) m) =
        seqToPointSet (kServerTwwStep d m (kServerTwwSeq d t m)) := by
      rw [kServerTwwSeq_succ_def]
      exact seqToPointSet_cast hpow.symm _
    have h1 : 1 ≤ (2 * d * m) ^ t := Nat.one_le_pow _ _ (by nlinarith)
    rw [heq_set, pointSetTwinWidth_kServerTwwStep hd hm hdm h1
      (kServerTwwSeq_inGeneralPosition hd hm) (kServerTwwSeq_mem_Ioo hd hm), iht, max_self]

/-- Triangle inequality along a discrete real path indexed by `ℕ`. -/
theorem path_variation_le_nat (f : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → |f b - f a| ≤ ∑ r ∈ Finset.Ico a b, |f (r + 1) - f r|
  | a, b, hab => by
    rcases Nat.exists_eq_add_of_le hab with ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have htri : |f (a + k + 1) - f a| ≤ |f (a + k + 1) - f (a + k)| + |f (a + k) - f a| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (f (a + k + 1) - f (a + k)) (f (a + k) - f a)
      linarith [ih (Nat.le_add_right a k)]

private theorem epoch_two_blocks_cost {d m L k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1)
    (p : Fin (2 * d * m * L + 1) → Fin k → ℝ) (i : Fin m) (srv : Fin k)
    {j₁ j₂ : Fin d} {b₁ b₂ : Bool} (hne : (j₁, b₁) ≠ (j₂, b₂)) (r₁ r₂ : Fin L)
    (h1 : p (twwIdx d m L i j₁ b₁ r₁).succ srv = kServerTwwStep d m X (twwIdx d m L i j₁ b₁ r₁))
    (h2 : p (twwIdx d m L i j₂ b₂ r₂).succ srv = kServerTwwStep d m X (twwIdx d m L i j₂ b₂ r₂)) :
    let pNat : ℕ → Fin k → ℝ := fun r s ↦
      if hr : r < 2 * d * m * L + 1 then p ⟨r, hr⟩ s else 0
    1 / (4 * (d : ℝ)) ≤
      ∑ r ∈ Finset.Ico (i.val * (2 * d * L)) ((i.val + 1) * (2 * d * L)),
        ∑ s : Fin k, |pNat (r + 1) s - pNat r s| := by
  intro pNat
  have hsep := kServerTwwStep_block_sep hd hm hX i hne r₁ r₂
  rw [← h1, ← h2] at hsep
  have hbounds : ∀ (j : Fin d) (b : Bool) (r : Fin L),
      i.val * (2 * d * L) ≤ (twwIdx d m L i j b r).val ∧
        (twwIdx d m L i j b r).val < (i.val + 1) * (2 * d * L) := fun j b r ↦ by
    rw [twwIdx_def]; have hj := j.isLt; have hr := r.isLt
    have h1' : (i.val * d + j.val) * 2 + (if b then 1 else 0) < (i.val + 1) * (2 * d) := by
      split_ifs <;> nlinarith
    have h2' : i.val * (2 * d) ≤ (i.val * d + j.val) * 2 + (if b then 1 else 0) := by
      split_ifs <;> nlinarith
    constructor <;> nlinarith
  have hstep : ∀ (u v : Fin (2 * d * m * L)),
      i.val * (2 * d * L) ≤ u.val → v.val < (i.val + 1) * (2 * d * L) → u ≤ v →
      |p v.succ srv - p u.succ srv| ≤
        ∑ r ∈ Finset.Ico (i.val * (2 * d * L)) ((i.val + 1) * (2 * d * L)),
          ∑ s : Fin k, |pNat (r + 1) s - pNat r s| := by
    intro u v hu hv huv
    have hvar := path_variation_le_nat (fun t ↦ pNat t srv) (Nat.succ_le_succ huv)
    have hu_eq : pNat (u.val + 1) srv = p u.succ srv := by
      dsimp [pNat]; rw [dite_eq_left (Nat.succ_lt_succ u.isLt)]; rfl
    have hv_eq : pNat (v.val + 1) srv = p v.succ srv := by
      dsimp [pNat]; rw [dite_eq_left (Nat.succ_lt_succ v.isLt)]; rfl
    rw [hu_eq, hv_eq] at hvar
    refine le_trans hvar (le_trans (Finset.sum_le_sum fun r _ ↦
      Finset.single_le_sum (f := fun s : Fin k ↦ |pNat (r + 1) s - pNat r s|)
        (fun s _ ↦ abs_nonneg _) (Finset.mem_univ srv))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  rcases le_total (twwIdx d m L i j₁ b₁ r₁) (twwIdx d m L i j₂ b₂ r₂) with hab | hba
  · rw [abs_sub_comm] at hsep
    exact le_trans hsep (hstep _ _ (hbounds j₁ b₁ r₁).1 (hbounds j₂ b₂ r₂).2 hab)
  · exact le_trans hsep (hstep _ _ (hbounds j₂ b₂ r₂).1 (hbounds j₁ b₁ r₁).2 hba)

private theorem fin2d_pair_ne {d : ℕ} {u₁ u₂ : Fin (2 * d)} (hne : u₁ ≠ u₂) :
    ((⟨u₁.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin d), decide (u₁.val % 2 = 1)) ≠
      (⟨u₂.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, decide (u₂.val % 2 = 1)) := by
  intro hpair
  have hj := congrArg (fun x : Fin d × Bool ↦ x.1.val) hpair
  have hb := congrArg (fun x : Fin d × Bool ↦ x.2) hpair
  dsimp only at hj hb
  have hm1 : u₁.val % 2 = u₂.val % 2 := by
    by_cases h1 : u₁.val % 2 = 1
    · have h2 : u₂.val % 2 = 1 := decide_eq_true_eq.mp (hb ▸ decide_eq_true_eq.mpr h1)
      omega
    · have : ¬ (u₂.val % 2 = 1) := decide_eq_false_iff_not.mp (hb ▸ decide_eq_false (by omega))
      omega
  exact hne (Fin.ext (by omega))

private theorem range_sum_eq_scheduleCost {d m L k N : ℕ} (hN : N = 2 * d * m * L)
    (p : Fin (N + 1) → Fin k → ℝ) :
    let p' : Fin (2 * d * m * L + 1) → Fin k → ℝ := fun idx ↦ p (idx.cast (by rw [hN]))
    let pNat : ℕ → Fin k → ℝ := fun r srv ↦
      if hr : r < 2 * d * m * L + 1 then p' ⟨r, hr⟩ srv else 0
    ∑ r ∈ Finset.range (m * (2 * d * L)), ∑ srv : Fin k, |pNat (r + 1) srv - pNat r srv| =
      kServerScheduleCost k N p := by
  intro p' pNat
  rw [kServerScheduleCost_def]
  refine Finset.sum_bij (fun r hr ↦ ⟨r, by
    have := Finset.mem_range.mp hr; rw [hN]; nlinarith⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr
      (by have : b.val < 2 * d * m * L := hN ▸ b.isLt; nlinarith), Fin.ext rfl⟩)
    (fun r hr ↦ Finset.sum_congr rfl fun srv _ ↦ ?_)
  have hrlt : r < 2 * d * m * L := by have := Finset.mem_range.mp hr; nlinarith
  dsimp only [pNat, p']
  rw [dite_eq_left (Nat.succ_lt_succ hrlt), dite_eq_left (Nat.lt_succ_of_lt hrlt)]; rfl

private theorem kServerScheduleCost_kServerTwwSeq_base {d m k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hk1 : k < 2 * d) {init : Fin k → ℝ} {p : Fin ((2 * d * m) ^ 1 + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k ((2 * d * m) ^ 1) 0 1 init (kServerTwwSeq d 1 m) p) :
    (m : ℝ) / (((8 * d : ℕ) ^ 1 : ℕ) : ℝ) ≤ kServerScheduleCost k ((2 * d * m) ^ 1) p := by
  classical
  let X₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hX₀_mem : ∀ r : Fin 1, X₀ r ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hpow1 : (2 * d * m) ^ 1 = 2 * d * m * 1 := by ring
  let p' : Fin (2 * d * m * 1 + 1) → Fin k → ℝ := fun idx ↦ p (idx.cast (by rw [hpow1]))
  let pNat : ℕ → Fin k → ℝ := fun r srv ↦
    if hr : r < 2 * d * m * 1 + 1 then p' ⟨r, hr⟩ srv else 0
  have hepoch : ∀ i : Fin m,
      1 / (4 * (d : ℝ)) ≤
        ∑ r ∈ Finset.Ico (i.val * (2 * d * 1)) ((i.val + 1) * (2 * d * 1)),
          ∑ srv : Fin k, |pNat (r + 1) srv - pNat r srv| := by
    intro i
    let blkIdx : Fin (2 * d) → Fin ((2 * d * m) ^ 1) := fun u ↦
      (twwIdx d m 1 i ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        (decide (u.val % 2 = 1)) 0).cast hpow1.symm
    let srvOf : Fin (2 * d) → Fin k := fun u ↦ (hp.2.2 (blkIdx u)).choose
    have hcard_lt : (Finset.univ : Finset (Fin k)).card <
        (Finset.univ : Finset (Fin (2 * d))).card := by simp [hk1]
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun u _ ↦ Finset.mem_univ (srvOf u)) with ⟨u₁, _, u₂, _, hu12, hsrv_eq⟩
    have hstep_eq : ∀ u : Fin (2 * d), kServerTwwSeq d 1 m (blkIdx u) =
        kServerTwwStep d m X₀ (twwIdx d m 1 i ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u.val % 2 = 1)) 0) := fun u ↦ by rw [kServerTwwSeq_succ_def]; rfl
    have h1 : p' (twwIdx d m 1 i ⟨u₁.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u₁.val % 2 = 1)) 0).succ (srvOf u₁) =
        kServerTwwStep d m X₀ (twwIdx d m 1 i ⟨u₁.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u₁.val % 2 = 1)) 0) := by
      have hs1 := (hp.2.2 (blkIdx u₁)).choose_spec
      change p (blkIdx u₁).succ (srvOf u₁) = kServerTwwSeq d 1 m (blkIdx u₁) at hs1
      rw [hstep_eq u₁] at hs1; exact hs1
    have h2 : p' (twwIdx d m 1 i ⟨u₂.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u₂.val % 2 = 1)) 0).succ (srvOf u₁) =
        kServerTwwStep d m X₀ (twwIdx d m 1 i ⟨u₂.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u₂.val % 2 = 1)) 0) := by
      have hs2 := (hp.2.2 (blkIdx u₂)).choose_spec
      change p (blkIdx u₂).succ (srvOf u₂) = kServerTwwSeq d 1 m (blkIdx u₂) at hs2
      rw [← hsrv_eq, hstep_eq u₂] at hs2; exact hs2
    exact epoch_two_blocks_cost hd hm hX₀_mem p' i (srvOf u₁) (fin2d_pair_ne hu12) 0 0 h1 h2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hepoch i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sum_Ico_epochs, range_sum_eq_scheduleCost hpow1 p] at hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h8d : (((8 * d : ℕ) ^ 1 : ℕ) : ℝ) = 8 * (d : ℝ) := by simp
  rw [h8d]
  have hle : (m : ℝ) / (8 * (d : ℝ)) ≤ (m : ℝ) * (1 / (4 * (d : ℝ))) := by
    have : (m : ℝ) * (1 / (4 * (d : ℝ))) = 2 * ((m : ℝ) / (8 * (d : ℝ))) := by
      field_simp [ne_of_gt hd_pos]; ring
    nlinarith [div_nonneg (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))]
  exact le_trans hle hsum

private theorem kServerScheduleCost_kServerTwwSeq_step {d t m k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hkt : k < (2 * d) ^ (t + 1))
    (iht : ∀ {k' : ℕ}, 1 ≤ k' → k' < (2 * d) ^ t →
      ∀ {init' : Fin k' → ℝ} {q : Fin ((2 * d * m) ^ t + 1) → Fin k' → ℝ},
        ValidKServerScheduleOn k' ((2 * d * m) ^ t) 0 1 init' (kServerTwwSeq d t m) q →
        (m : ℝ) / (((8 * d : ℕ) ^ t : ℕ) : ℝ) ≤ kServerScheduleCost k' ((2 * d * m) ^ t) q)
    {init : Fin k → ℝ} {p : Fin ((2 * d * m) ^ (t + 1) + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k ((2 * d * m) ^ (t + 1)) 0 1 init
      (kServerTwwSeq d (t + 1) m) p) :
    (m : ℝ) / (((8 * d : ℕ) ^ (t + 1) : ℕ) : ℝ) ≤
      kServerScheduleCost k ((2 * d * m) ^ (t + 1)) p := by
  classical
  let L := (2 * d * m) ^ t
  have hL_pos : 1 ≤ L := Nat.one_le_pow _ _ (by nlinarith)
  have hpow_succ : (2 * d * m) ^ (t + 1) = 2 * d * m * L := by rw [pow_succ, Nat.mul_comm]
  let p' : Fin (2 * d * m * L + 1) → Fin k → ℝ := fun idx ↦ p (idx.cast (by rw [hpow_succ]))
  let pNat : ℕ → Fin k → ℝ := fun r srv ↦
    if hr : r < 2 * d * m * L + 1 then p' ⟨r, hr⟩ srv else 0
  let act : Fin m → Fin (2 * d) → Finset (Fin k) := fun i u ↦
    Finset.univ.filter fun srv : Fin k ↦
      ∃ r : Fin L,
        p' (twwIdx d m L i ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          (decide (u.val % 2 = 1)) r).succ srv =
        kServerTwwStep d m (kServerTwwSeq d t m)
          (twwIdx d m L i ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
            (decide (u.val % 2 = 1)) r)
  have hepoch : ∀ i : Fin m,
      1 / (4 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ)) ≤
        ∑ r ∈ Finset.Ico (i.val * (2 * d * L)) ((i.val + 1) * (2 * d * L)),
          ∑ srv : Fin k, |pNat (r + 1) srv - pNat r srv| := by
    intro i
    by_cases hsat : ∀ u : Fin (2 * d), (2 * d) ^ t ≤ (act i u).card
    · have hsum_gt : k < ∑ u : Fin (2 * d), (act i u).card := by
        have h1 : (2 * d) ^ (t + 1) ≤ ∑ u : Fin (2 * d), (act i u).card := by
          calc (2 * d) ^ (t + 1) = (2 * d) * (2 * d) ^ t := by rw [pow_succ, Nat.mul_comm]
            _ = ∑ _ : Fin (2 * d), (2 * d) ^ t := by simp
            _ ≤ ∑ u : Fin (2 * d), (act i u).card := Finset.sum_le_sum fun u _ ↦ hsat u
        omega
      have hex_srv : ∃ (srv : Fin k) (u₁ u₂ : Fin (2 * d)),
          u₁ ≠ u₂ ∧ srv ∈ act i u₁ ∧ srv ∈ act i u₂ := by
        by_contra hall; push Not at hall
        have hcard_le : ∀ srv : Fin k,
            (Finset.univ.filter fun u : Fin (2 * d) ↦ srv ∈ act i u).card ≤ 1 := fun srv ↦
          Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
            by_contra hne
            exact hall srv u₁ u₂ hne (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
        have hswap : ∑ u : Fin (2 * d), (act i u).card =
            ∑ srv : Fin k, (Finset.univ.filter fun u : Fin (2 * d) ↦ srv ∈ act i u).card := by
          simp only [Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and, act]
          rw [Finset.sum_comm]
        have hle_k : ∑ u : Fin (2 * d), (act i u).card ≤ k := by
          rw [hswap]; exact le_trans (Finset.sum_le_sum fun srv _ ↦ hcard_le srv) (by simp)
        omega
      rcases hex_srv with ⟨srv, u₁, u₂, hu12, hs1, hs2⟩
      rcases (Finset.mem_filter.mp hs1).2 with ⟨r₁, hr₁⟩
      rcases (Finset.mem_filter.mp hs2).2 with ⟨r₂, hr₂⟩
      have hcost1 := epoch_two_blocks_cost hd hm (kServerTwwSeq_mem_Ioo hd hm) p' i srv
        (fin2d_pair_ne hu12) r₁ r₂ hr₁ hr₂
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have h8d_ge1 : (1 : ℝ) ≤ (((8 * d : ℕ) ^ t : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow t (8 * d) (by omega)
      exact le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_mul_of_one_le_right (by positivity) h8d_ge1)) hcost1
    · push Not at hsat
      rcases hsat with ⟨u, hu_lt⟩
      let j : Fin d := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      let b : Bool := decide (u.val % 2 = 1)
      let offset := ((i.val * d + j.val) * 2 + if b then 1 else 0) * L
      have hS_pos : 1 ≤ (act i u).card := by
        let idx0 : Fin ((2 * d * m) ^ (t + 1)) :=
          (twwIdx d m L i j b ⟨0, hL_pos⟩).cast hpow_succ.symm
        rcases hp.2.2 idx0 with ⟨srv0, hsrv0⟩
        refine Finset.card_pos.mpr ⟨srv0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨0, hL_pos⟩, ?_⟩⟩
        change p idx0.succ srv0 = kServerTwwSeq d (t + 1) m idx0 at hsrv0
        rw [kServerTwwSeq_succ_def] at hsrv0; exact hsrv0
      have hoff_le : offset + L ≤ (2 * d * m) ^ (t + 1) := by
        rw [hpow_succ]; dsimp [offset]; have hi := i.isLt; have hj := j.isLt
        have h1 : (i.val * d + j.val) * 2 + (if b then 1 else 0) + 1 ≤ 2 * d * m := by
          split_ifs <;> nlinarith
        nlinarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      let sc : ℝ := if b then -(4 * (d : ℝ) * (m : ℝ)) else 4 * (d : ℝ) * (m : ℝ)
      let c : ℝ := if b then 4 * (j : ℝ) * (m : ℝ) + 3 * (m : ℝ) - (i : ℝ)
        else -(4 * (m : ℝ) * (j : ℝ) + (i : ℝ))
      have hsc_abs : |sc| = 4 * (d : ℝ) * (m : ℝ) := by
        dsimp [sc]; split_ifs
        · rw [abs_neg, abs_of_pos (by positivity)]
        · exact abs_of_pos (by positivity)
      have hsub_cost := subsegment_rescaled_cost_ge hoff_le (act i u)
        (fun r ↦ by
          let idx : Fin ((2 * d * m) ^ (t + 1)) := ⟨offset + r.val, by omega⟩
          rcases hp.2.2 idx with ⟨srv, hsrv⟩
          have hidx_eq : idx = (twwIdx d m L i j b r).cast hpow_succ.symm := by
            ext; dsimp [idx, offset]; rw [twwIdx_def]
          have hsrv_mem : srv ∈ act i u := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ?_⟩
            have hs1 : p idx.succ srv = kServerTwwSeq d (t + 1) m idx := hsrv
            rw [hidx_eq, kServerTwwSeq_succ_def] at hs1; exact hs1
          exact ⟨srv, hsrv_mem, hsrv⟩)
        (fun r ↦ ⟨le_of_lt (kServerTwwSeq_mem_Ioo hd hm r).1,
          le_of_lt (kServerTwwSeq_mem_Ioo hd hm r).2⟩)
        c sc
        (fun r ↦ by
          have hidx_eq : (⟨offset + r.val, by omega⟩ : Fin ((2 * d * m) ^ (t + 1))) =
              (twwIdx d m L i j b r).cast hpow_succ.symm := by
            ext; dsimp [offset]; rw [twwIdx_def]
          rw [hidx_eq, kServerTwwSeq_succ_def]
          simp only [Fin.cast_cast, Fin.cast_refl, id_eq]
          have hdm_ne : (4 * (d : ℝ) * (m : ℝ)) ≠ 0 := by positivity
          cases hb : b
          · simp only [c, sc, hb, Bool.false_eq_true, ↓reduceIte]
            rw [kServerTwwStep_apply_false]; field_simp [hdm_ne]; ring
          · simp only [c, sc, hb, ↓reduceIte]
            rw [kServerTwwStep_apply_true]; field_simp [hdm_ne]; ring)
        (fun init' q hq ↦ iht hS_pos hu_lt hq)
      rw [hsc_abs] at hsub_cost
      have hsum_eq : ∑ r : Fin L, ∑ srv : Fin k,
            |p ⟨offset + r.val + 1, by omega⟩ srv - p ⟨offset + r.val, by omega⟩ srv| =
          ∑ r ∈ Finset.Ico offset (offset + L),
            ∑ srv : Fin k, |pNat (r + 1) srv - pNat r srv| := by
        refine Finset.sum_bij (fun r _ ↦ offset + r.val)
          (fun r _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := r.isLt; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun r hr ↦ ⟨⟨r - offset, by rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩; omega⟩,
            Finset.mem_univ _, by rcases Finset.mem_Ico.mp hr with ⟨h1, _⟩; dsimp only; omega⟩)
          (fun r _ ↦ Finset.sum_congr rfl fun srv _ ↦ ?_)
        have hrlt : offset + r.val < 2 * d * m * L := by have := r.isLt; omega
        dsimp only [pNat, p']
        rw [dite_eq_left (Nat.succ_lt_succ hrlt), dite_eq_left (Nat.lt_succ_of_lt hrlt)]; rfl
      rw [hsum_eq] at hsub_cost
      have hdiv : 1 / (4 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ)) ≤
          ∑ r ∈ Finset.Ico offset (offset + L),
            ∑ srv : Fin k, |pNat (r + 1) srv - pNat r srv| := by
        have hmul_pos : (0 : ℝ) < 4 * (d : ℝ) * (m : ℝ) := by positivity
        have h1 : (4 * (d : ℝ) * (m : ℝ)) *
            (1 / (4 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ))) =
            (m : ℝ) / (((8 * d : ℕ) ^ t : ℕ) : ℝ) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]
        rw [← h1] at hsub_cost; exact le_of_mul_le_mul_left hsub_cost hmul_pos
      refine le_trans hdiv (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
      dsimp [offset] at hr1 hr2; have hj := j.isLt
      have h1 : i.val * (2 * d) ≤ (i.val * d + j.val) * 2 + (if b then 1 else 0) := by
        split_ifs <;> nlinarith
      have h2 : (i.val * d + j.val) * 2 + (if b then 1 else 0) + 1 ≤ (i.val + 1) * (2 * d) := by
        split_ifs <;> nlinarith
      exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hepoch i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sum_Ico_epochs, range_sum_eq_scheduleCost hpow_succ p] at hsum
  have h8d_pow : (((8 * d : ℕ) ^ (t + 1) : ℕ) : ℝ) =
      8 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ) := by
    rw [pow_succ, Nat.mul_comm]; push_cast; ring
  rw [h8d_pow]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h8d_pos : (0 : ℝ) < (((8 * d : ℕ) ^ t : ℕ) : ℝ) := by positivity
  have hle : (m : ℝ) / (8 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ)) ≤
      (m : ℝ) * (1 / (4 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ))) := by
    have : (m : ℝ) * (1 / (4 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ))) =
        2 * ((m : ℝ) / (8 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ))) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt h8d_pos]; ring
    nlinarith [div_nonneg (Nat.cast_nonneg m) (by positivity :
      (0 : ℝ) ≤ 8 * (d : ℝ) * (((8 * d : ℕ) ^ t : ℕ) : ℝ))]
  exact le_trans hle hsum

/-- Stronger form of **Lemma (`p:k-server-tww-constr`)** for arbitrary initial server positions:
for `1 ≤ d`, `1 ≤ t`, `1 ≤ m`, and `1 ≤ k < (2 * d) ^ t`, every valid `k`-server schedule on
`[0, 1]` for `kServerTwwSeq d t m` has movement cost at least `m / (8 * d) ^ t`. -/
theorem kServerScheduleCost_kServerTwwSeq_ge {d t m k : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hkt : k < (2 * d) ^ t)
    {init : Fin k → ℝ} {p : Fin ((2 * d * m) ^ t + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k ((2 * d * m) ^ t) 0 1 init (kServerTwwSeq d t m) p) :
    (m : ℝ) / (((8 * d : ℕ) ^ t : ℕ) : ℝ) ≤ kServerScheduleCost k ((2 * d * m) ^ t) p := by
  induction t, ht using Nat.le_induction generalizing k init with
  | base => exact kServerScheduleCost_kServerTwwSeq_base hd hm (by simpa using hkt) hp
  | succ t ht iht => exact kServerScheduleCost_kServerTwwSeq_step hd hm hkt iht hp

/-- **Lemma (`p:k-server-tww-constr`)**: for `1 ≤ d`, `1 ≤ t`, `1 ≤ m`, and `1 ≤ k < (2 * d) ^ t`,
any offline `k`-server schedule on `kServerTwwSeq d t m` has cost at least `m / (8 * d) ^ t`. -/
theorem kServerOpt_kServerTwwSeq_ge {d t m k : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hkt : k < (2 * d) ^ t) :
    (m : ℝ) / (((8 * d : ℕ) ^ t : ℕ) : ℝ) ≤
      kServerOpt k ((2 * d * m) ^ t) (kServerTwwSeq d t m) := by
  refine le_kServerOpt hk (fun idx ↦ ⟨le_of_lt (kServerTwwSeq_mem_Ioo hd hm idx).1,
    le_of_lt (kServerTwwSeq_mem_Ioo hd hm idx).2⟩) fun p hp ↦ ?_
  exact kServerScheduleCost_kServerTwwSeq_ge hd ht hm hk hkt ⟨funext hp.1, hp.2.1, hp.2.2⟩

end Papers.arxiv_2310_04236
