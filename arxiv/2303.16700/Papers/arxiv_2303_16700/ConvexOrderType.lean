module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.RadialSort

/-!
# Convex Position Characterizations and Convex Order-Type Uniqueness

Establishes the radial determinant and consecutive-turn characterizations of convex position
(`isInConvexPosition_iff_forall_orientDet_radial_pos` and
`isInConvexPosition_iff_consecutive_orientDet_radial_pos`), invariance of `IsInConvexPosition`
under order-type equivalence, and uniqueness of the convex order type (including
`sameOrderType_convexHexagon_iff` for $C_6$), adapted from Section 1 of J. Leaños, Christophe
Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are almost
all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- `orientDet_pos_of_consecutive_turns`, `isInConvexPosition_of_forall_orientDet_pos`,
  `isInConvexPosition_iff_forall_orientDet_radial_pos`,
  `isInConvexPosition_iff_consecutive_orientDet_radial_pos`.
- `sameOrientedOrderType_of_isInConvexPosition`, `sameOrderType_of_isInConvexPosition`,
  `SameOrderType.isInConvexPosition_iff`, `SameOrientedOrderType.isInConvexPosition_iff`,
  `sameOrientedOrderType_convexHexagon_iff`, `sameOrderType_convexHexagon_iff`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 251–278): order-type equivalence $P \sim Q$, unique convex
  $6$-point order type $C_6$ (`sameOrderType_convexHexagon_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Consecutive Turns, Convex Position, and Order Types of Convex Sets -/

section ConvexPositionAndOrderTypes

/-- If `p : Fin n → ℝ²` is radially sorted counterclockwise around `p 0` and every consecutive
non-pivot triple `(i, i + 1, i + 2)` (`1 ≤ i`, `i + 2 < n`) makes a strict left turn, then every
strictly increasing triple `i < j < k` in `Fin n` makes a strict left turn. -/
theorem orientDet_pos_of_consecutive_turns {n : ℕ} [NeZero n]
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ ⦃i j : Fin n⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j))
    (hconsec : ∀ (i : ℕ) (hi : i + 2 < n), 1 ≤ i →
      0 < orientDet (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) (p ⟨i + 2, hi⟩))
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < orientDet (p i) (p j) (p k) := by
  suffices hmain : ∀ d : ℕ, ∀ ⦃i j k : Fin n⦄, i < j → j < k → k.val - i.val ≤ d →
      0 < orientDet (p i) (p j) (p k) from
    hmain (k.val - i.val) hij hjk le_rfl
  intro d
  induction d with
  | zero => intro _ _ _ hij hjk hd; omega
  | succ d ih =>
    intro i j k hij hjk hd
    by_cases hi0 : i = 0
    · subst hi0; exact h0 hij hjk
    · have hi_pos : (0 : Fin n) < i := Nat.pos_of_ne_zero fun h ↦
        hi0 (Fin.ext (h.trans (Fin.val_zero n).symm))
      have hi1 : 1 ≤ i.val := by rwa [Fin.lt_def, Fin.val_zero] at hi_pos
      by_cases hspan : k.val - i.val ≤ d
      · exact ih hij hjk hspan
      · by_cases hd2 : k.val - i.val = 2
        · have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [show i = ⟨i.val, i.isLt⟩ from rfl, hj_eq, hk_eq]
          exact hconsec i.val (by omega) hi1
        · by_cases hjk_gap : j.val + 1 < k.val
          · let m : Fin n := ⟨j.val + 1, by omega⟩
            have hjm : j < m := by rw [Fin.lt_def]; dsimp only [m]; omega
            have hmk : m < k := by rw [Fin.lt_def]; exact hjk_gap
            have hijm := ih hij hjm (by dsimp only [m]; omega)
            have hjmk := ih hjm hmk (by omega)
            have h0ij := h0 hi_pos hij
            have h0jm := h0 (lt_trans hi_pos hij) hjm
            have h0jk := h0 (lt_trans hi_pos hij) hjk
            have hpl : orientDet (p 0) (p i) (p j) * orientDet (p j) (p m) (p k) -
                orientDet (p 0) (p j) (p m) * orientDet (p i) (p j) (p k) +
                orientDet (p 0) (p j) (p k) * orientDet (p i) (p j) (p m) = 0 := by
              have h := orientDet_plucker (p j) (p 0) (p i) (p m) (p k)
              simp only [orientDet_eq] at h ⊢
              linarith
            nlinarith
          · have hij_gap : i.val + 1 < j.val := by omega
            let m : Fin n := ⟨i.val + 1, by omega⟩
            have him : i < m := by rw [Fin.lt_def]; dsimp only [m]; omega
            have hmj : m < j := by rw [Fin.lt_def]; exact hij_gap
            have himj := ih him hmj (by omega)
            have hmjk := ih hmj hjk (by dsimp only [m]; omega)
            have h0ij := h0 hi_pos hij
            have h0mj := h0 (lt_trans hi_pos him) hmj
            have h0jk := h0 (lt_trans hi_pos hij) hjk
            have hpl : -orientDet (p 0) (p i) (p j) * orientDet (p m) (p j) (p k) +
                orientDet (p 0) (p m) (p j) * orientDet (p i) (p j) (p k) -
                orientDet (p 0) (p j) (p k) * orientDet (p i) (p m) (p j) = 0 := by
              have h := orientDet_plucker (p j) (p 0) (p i) (p m) (p k)
              simp only [orientDet_eq] at h ⊢
              linarith
            nlinarith

private lemma mem_convexHull_triple_of_orientDet_pos
    {u v t w : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 < orientDet v t w) (h2 : 0 < orientDet t u w) (h3 : 0 < orientDet u v w) :
    w ∈ convexHull ℝ ({u, v, t} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let α := orientDet v t w
  let β := orientDet t u w
  let δ := orientDet u v w
  let S := orientDet u v t
  have hS_eq : α + β + δ = S := by simp only [α, β, δ, S, orientDet_eq]; ring
  have hS_pos : 0 < S := by linarith
  have hab_pos : 0 < α + β := by linarith
  have hw_comb : (α / S) • u + (β / S) • v + (δ / S) • t = w := by
    refine planePoint_ext ?_ ?_ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
       field_simp [hS_pos.ne']; simp only [α, β, δ, S, orientDet_eq]; ring)
  have hconv_set := convex_convexHull ℝ ({u, v, t} : Set (EuclideanSpace ℝ (Fin 2)))
  have hmem_uv : (α / (α + β)) • u + (β / (α + β)) • v ∈
      convexHull ℝ ({u, v, t} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv_set (subset_convexHull ℝ _ (Set.mem_insert u {v, t}))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem u (Set.mem_insert v {t})))
      (div_nonneg h1.le hab_pos.le) (div_nonneg h2.le hab_pos.le)
      (by field_simp [hab_pos.ne'])
  have hmem_w := hconv_set hmem_uv
    (subset_convexHull ℝ _ (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v rfl)))
    (div_nonneg hab_pos.le hS_pos.le) (div_nonneg h3.le hS_pos.le)
    (by field_simp [hS_pos.ne']; linarith)
  have heq_w : ((α + β) / S) • ((α / (α + β)) • u + (β / (α + β)) • v) + (δ / S) • t =
      (α / S) • u + (β / S) • v + (δ / S) • t := by
    refine planePoint_ext ?_ ?_ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
       field_simp [hab_pos.ne', hS_pos.ne'])
  rwa [heq_w, hw_comb] at hmem_w

private lemma false_of_isInConvexPosition_of_orientDet_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {u v t w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ P) (hv : v ∈ P) (ht : t ∈ P) (hw : w ∈ P)
    (huw : u ≠ w) (hvw : v ≠ w) (htw : t ≠ w)
    (h1 : 0 < orientDet v t w) (h2 : 0 < orientDet t u w) (h3 : 0 < orientDet u v w) :
    False := by
  have hmem_tri := mem_convexHull_triple_of_orientDet_pos h1 h2 h3
  have hsub : ({u, v, t} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (P : Set (EuclideanSpace ℝ (Fin 2))) \ {w} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hu, huw⟩
    · exact ⟨hv, hvw⟩
    · exact ⟨ht, htw⟩
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv w hw
    (convexHull_mono hsub hmem_tri)

private def succFin {n : ℕ} (hn3 : 3 ≤ n) (r : Fin n) : Fin n :=
  if h : r.val + 1 < n then ⟨r.val + 1, h⟩ else ⟨0, by omega⟩

private def predFin {n : ℕ} (hn3 : 3 ≤ n) (r : Fin n) : Fin n :=
  if h : 0 < r.val then ⟨r.val - 1, by omega⟩ else ⟨n - 1, by omega⟩

private lemma orientDet_succFin_pos_of_ne {n : ℕ} (hn3 : 3 ≤ n)
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hpos : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (p i) (p j) (p k))
    (m s : Fin n) (hsm : s ≠ m) (hss : s ≠ succFin hn3 m) :
    0 < orientDet (p m) (p (succFin hn3 m)) (p s) := by
  unfold succFin at hss ⊢
  split_ifs with hm
  · split_ifs at hss
    have hsm_val : s.val ≠ m.val := fun h ↦ hsm (Fin.ext h)
    have hss_val : s.val ≠ m.val + 1 := fun h ↦ hss (Fin.ext h)
    rcases lt_or_gt_of_ne hsm_val with hslt | hsgt
    · have hcyc : orientDet (p m) (p ⟨m.val + 1, hm⟩) (p s) =
          orientDet (p s) (p m) (p ⟨m.val + 1, hm⟩) := by simp only [orientDet_eq]; ring
      rw [hcyc]
      exact hpos hslt (by rw [Fin.lt_def]; dsimp only; omega)
    · exact hpos (by rw [Fin.lt_def]; dsimp only; omega)
        (by rw [Fin.lt_def]; dsimp only; omega)
  · split_ifs at hss
    have hs0 : 0 < s.val := Nat.pos_of_ne_zero fun h ↦ hss (Fin.ext h)
    have hsm_lt : s.val < m.val := by
      have hne : s.val ≠ m.val := fun h ↦ hsm (Fin.ext h)
      omega
    have hcyc : orientDet (p m) (p ⟨0, by omega⟩) (p s) =
        orientDet (p ⟨0, by omega⟩) (p s) (p m) := by simp only [orientDet_eq]; ring
    rw [hcyc]
    exact hpos (by rw [Fin.lt_def]; exact hs0) (by rw [Fin.lt_def]; exact hsm_lt)

private lemma succFin_predFin {n : ℕ} (hn3 : 3 ≤ n) (r : Fin n) :
    succFin hn3 (predFin hn3 r) = r := by
  unfold predFin succFin
  by_cases hr : 0 < r.val
  · have hlt : (⟨r.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp only; omega
    rw [dite_eq_left hr, dite_eq_left hlt]
    exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right hr]
    have hfalse : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp only; omega
    rw [dite_eq_right hfalse]
    exact Fin.ext (by dsimp only; omega)

private lemma predFin_ne_succFin {n : ℕ} (hn3 : 3 ≤ n) (r : Fin n) :
    predFin hn3 r ≠ succFin hn3 r := by
  unfold predFin succFin
  intro heq
  have hval := congrArg Fin.val heq
  split_ifs at hval <;> dsimp only at hval <;> omega

private lemma convex_pos_sum_orientDet (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 < orientDet u₁ u₂ z + orientDet v₁ v₂ z} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  rw [show a = 1 - b by linarith, orientDet_affineComb_right, orientDet_affineComb_right]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hx
  · nlinarith

/-- Any finite planar point set admitting a vertex enumeration `p : Fin n ≃ ↥P` (`3 ≤ n`) in which
every strictly increasing triple `i < j < k` has positive `orientDet` is in convex position. -/
theorem isInConvexPosition_of_forall_orientDet_pos {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (hn3 : 3 ≤ n) (p : Fin n ≃ ↥P)
    (hpos : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (p i).1 (p j).1 (p k).1) :
    IsInConvexPosition P := by
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.mpr fun x hx hxmem ↦ ?_
  obtain ⟨r, hr_eq⟩ := p.surjective ⟨x, Finset.mem_coe.mp hx⟩
  have hx_val : (p r).1 = x := congrArg Subtype.val hr_eq
  subst hx_val
  let rPrev := predFin hn3 r
  let rNext := succFin hn3 r
  let H : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | 0 < orientDet (p r).1 (p rNext).1 z + orientDet (p rPrev).1 (p r).1 z}
  have hsub : (P : Set (EuclideanSpace ℝ (Fin 2))) \ {(p r).1} ⊆ H := by
    rintro y ⟨hyP, hyne⟩
    obtain ⟨s, hs_eq⟩ := p.surjective ⟨y, Finset.mem_coe.mp hyP⟩
    have hy_val : (p s).1 = y := congrArg Subtype.val hs_eq
    subst hy_val
    have hsr : s ≠ r := fun h ↦ hyne (congrArg (fun idx ↦ (p idx).1) h)
    rw [Set.mem_ofPred_eq]
    have heq_r : r = succFin hn3 rPrev := (succFin_predFin hn3 r).symm
    by_cases hs_next : s = rNext
    · subst hs_next
      rw [orientDet_self_right, zero_add]
      simpa [← heq_r] using orientDet_succFin_pos_of_ne hn3 (p := fun i ↦ (p i).1) hpos
        rPrev rNext (predFin_ne_succFin hn3 r).symm (by rw [← heq_r]; exact hsr)
    · by_cases hs_prev : s = rPrev
      · subst hs_prev
        rw [orientDet_self_mid, add_zero]
        exact orientDet_succFin_pos_of_ne hn3 (p := fun i ↦ (p i).1) hpos r rPrev hsr hs_next
      · have h1 := orientDet_succFin_pos_of_ne hn3 (p := fun i ↦ (p i).1) hpos r s hsr hs_next
        have h2 : 0 < orientDet (p rPrev).1 (p r).1 (p s).1 := by
          simpa [← heq_r] using orientDet_succFin_pos_of_ne hn3 (p := fun i ↦ (p i).1) hpos
            rPrev s hs_prev (by rw [← heq_r]; exact hsr)
        linarith
  have hmem : (p r).1 ∈ H := convexHull_min hsub (convex_pos_sum_orientDet _ _ _ _) hxmem
  dsimp only [H] at hmem
  rw [Set.mem_ofPred_eq, orientDet_self_mid, orientDet_self_right, add_zero] at hmem
  exact lt_irrefl 0 hmem

/-- Radial-sorting characterization of convex position: a general-position planar point set `P` of
cardinality `n ≥ 3` is in convex position if and only if every strictly increasing triple
`i < j < k` under `radialOrderEquiv` has positive orientation determinant. -/
theorem isInConvexPosition_iff_forall_orientDet_radial_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    IsInConvexPosition P ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k →
        0 < orientDet (radialOrderEquiv hP hn hn3 i)
          (radialOrderEquiv hP hn hn3 j) (radialOrderEquiv hP hn hn3 k) := by
  let p := radialOrderEquiv hP hn hn3
  refine ⟨fun hconv i j k hij hjk ↦ ?_,
    fun hpos ↦ isInConvexPosition_of_forall_orientDet_pos hn3 p hpos⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    exact orientDet_radialOrderEquiv_zero_pos_of_val_pos hP hn hn3
      (by rw [Fin.lt_def, hi_eq] at hij; exact hij) hjk
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    let z0 : Fin n := ⟨0, by omega⟩
    have h0ij := orientDet_radialOrderEquiv_zero_pos_of_val_pos hP hn hn3 hi_pos hij
    have h0jk := orientDet_radialOrderEquiv_zero_pos_of_val_pos hP hn hn3 (lt_trans hi_pos hij) hjk
    have hij_ne : (p i).1 ≠ (p j).1 := fun h ↦ hij.ne (p.injective (Subtype.ext h))
    have hjk_ne : (p j).1 ≠ (p k).1 := fun h ↦ hjk.ne (p.injective (Subtype.ext h))
    have hik_ne : (p i).1 ≠ (p k).1 :=
      fun h ↦ (lt_trans hij hjk).ne (p.injective (Subtype.ext h))
    have hz0j_ne : (p z0).1 ≠ (p j).1 := fun h ↦ by
      have : 0 = j.val := congrArg Fin.val (p.injective (Subtype.ext h))
      rw [Fin.lt_def] at hij; omega
    have hdet_ne := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
      (p i).2 (p j).2 (p k).2 hij_ne hjk_ne hik_ne
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · exfalso
      refine false_of_isInConvexPosition_of_orientDet_pos hconv
        (p z0).2 (p i).2 (p k).2 (p j).2 hz0j_ne hij_ne hjk_ne.symm ?_ ?_ h0ij
      · rw [orientDet_swap_right]; linarith
      · have hcyc : orientDet (p k).1 (p z0).1 (p j).1 =
            orientDet (p z0).1 (p j).1 (p k).1 := by simp only [orientDet_eq]; ring
        rwa [hcyc]
    · exact hpos

/-- Consecutive-turn radial characterization of convex position: a general-position planar set `P`
of cardinality `n ≥ 3` is in convex position if and only if every consecutive non-pivot triple
`(i, i + 1, i + 2)` (`1 ≤ i`, `i + 2 < n`) under `radialOrderEquiv` has positive orientation
determinant. -/
theorem isInConvexPosition_iff_consecutive_orientDet_radial_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    IsInConvexPosition P ↔
      ∀ (i : ℕ) (hi : i + 2 < n), 1 ≤ i →
        0 < orientDet (radialOrderEquiv hP hn hn3 ⟨i, by omega⟩)
          (radialOrderEquiv hP hn hn3 ⟨i + 1, by omega⟩)
          (radialOrderEquiv hP hn hn3 ⟨i + 2, hi⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [isInConvexPosition_iff_forall_orientDet_radial_pos hP hn hn3]
  refine ⟨fun h i hi _ ↦ h (by rw [Fin.lt_def]; dsimp only; omega)
      (by rw [Fin.lt_def]; dsimp only; omega),
    fun hconsec i j k hij hjk ↦
      orientDet_pos_of_consecutive_turns (p := fun m ↦ (radialOrderEquiv hP hn hn3 m).1)
        (orientDet_radialOrderEquiv_zero_pos hP hn hn3) hconsec hij hjk⟩

private lemma tripleOrientation_eq_of_forall_lt_pos {n : ℕ}
    {p q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (p i) (p j) (p k))
    (hq : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (q i) (q j) (q k))
    (i j k : Fin n) :
    tripleOrientation (p i) (p j) (p k) = tripleOrientation (q i) (q j) (q k) := by
  have hlt_eq : ∀ ⦃a b c : Fin n⦄, a < b → b < c →
      tripleOrientation (p a) (p b) (p c) = tripleOrientation (q a) (q b) (q c) := fun a b c h1 h2 ↦
    (tripleOrientation_eq_one_iff.mpr (hp h1 h2)).trans
      (tripleOrientation_eq_one_iff.mpr (hq h1 h2)).symm
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact hlt_eq hij hjk
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_right (p i) (p k) (p j),
          tripleOrientation_swap_right (q i) (q k) (q j), hlt_eq hik hjk]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
      · rw [tripleOrientation_cycle (p k) (p i) (p j),
          tripleOrientation_cycle (q k) (q i) (q j), hlt_eq hik hij]
  · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _),
      tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _)]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_left (p j) (p i) (p k),
          tripleOrientation_swap_left (q j) (q i) (q k), hlt_eq hij hik]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
      · rw [← tripleOrientation_cycle (p i) (p j) (p k),
          ← tripleOrientation_cycle (q i) (q j) (q k), hlt_eq hjk hik]
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
    · rw [tripleOrientation_swap_left (p j) (p i) (p k),
        tripleOrientation_cycle (p k) (p j) (p i),
        tripleOrientation_swap_left (q j) (q i) (q k),
        tripleOrientation_cycle (q k) (q j) (q i), hlt_eq hjk hij]

private lemma isInConvexPosition_of_card_le_two {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : P.card ≤ 2) : IsInConvexPosition P := by
  classical
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.mpr fun x hx hxmem ↦ ?_
  have hxP : x ∈ P := Finset.mem_coe.mp hx
  rw [← Finset.coe_erase x P] at hxmem
  have hce : (P.erase x).card ≤ 1 := by have := Finset.card_erase_of_mem hxP; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hce with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, convexHull_empty] at hxmem
    exact hxmem
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
    have hxy : x ≠ y := (Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)).symm
    rw [hy, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxmem
    exact hxy hxmem

/-- Any two finite planar point sets `P` and `Q` in general and convex position of equal cardinality
have the same oriented order type. -/
theorem sameOrientedOrderType_of_isInConvexPosition
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q)
    (hPconv : IsInConvexPosition P) (hQconv : IsInConvexPosition Q)
    (hcard : P.card = Q.card) :
    SameOrientedOrderType P Q := by
  by_cases hn3 : 3 ≤ P.card
  · let n := P.card
    have hnP : P.card = n := rfl
    have hnQ : Q.card = n := hcard.symm
    let eP := radialOrderEquiv hP hnP hn3
    let eQ := radialOrderEquiv hQ hnQ hn3
    have hPpos := (isInConvexPosition_iff_forall_orientDet_radial_pos hP hnP hn3).mp hPconv
    have hQpos := (isInConvexPosition_iff_forall_orientDet_radial_pos hQ hnQ hn3).mp hQconv
    refine ⟨eP.symm.trans eQ, fun a b c ↦ ?_⟩
    obtain ⟨i, rfl⟩ := eP.surjective a
    obtain ⟨j, rfl⟩ := eP.surjective b
    obtain ⟨k, rfl⟩ := eP.surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact tripleOrientation_eq_of_forall_lt_pos (p := fun m ↦ (eP m).1)
      (q := fun m ↦ (eQ m).1) hPpos hQpos i j k
  · classical
    let γ : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simp [hcard])
    refine ⟨γ, fun a b c ↦ ?_⟩
    by_cases hab : a = b
    · subst hab
      rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _)]
    · by_cases hbc : b = c
      · subst hbc
        rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
      · by_cases hac : a = c
        · subst hac
          rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
            tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
        · exfalso
          have hSle : ({a, b, c} : Finset ↥P).card ≤ Fintype.card ↥P := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]),
            Finset.card_singleton, Fintype.card_coe] at hSle
          omega

/-- Any two finite planar point sets `P` and `Q` in general and convex position of equal cardinality
have the same unoriented order type. -/
theorem sameOrderType_of_isInConvexPosition
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q)
    (hPconv : IsInConvexPosition P) (hQconv : IsInConvexPosition Q)
    (hcard : P.card = Q.card) :
    SameOrderType P Q :=
  (sameOrientedOrderType_of_isInConvexPosition hP hQ hPconv hQconv hcard).sameOrderType

/-- Order-type equivalence between general-position planar point sets preserves and reflects convex
position. -/
theorem SameOrderType.isInConvexPosition_iff
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q)
    (hPQ : SameOrderType P Q) :
    IsInConvexPosition P ↔ IsInConvexPosition Q := by
  suffices hdir : ∀ {A B : Finset (EuclideanSpace ℝ (Fin 2))},
      IsInGeneralPosition A → IsInGeneralPosition B → SameOrderType A B →
        IsInConvexPosition B → IsInConvexPosition A from
    ⟨hdir hQ hP hPQ.symm, hdir hP hQ hPQ⟩
  intro A B hA hB hAB hBconv
  by_cases hn3 : 3 ≤ A.card
  · by_contra hnotA
    rw [isInConvexPosition_iff_forall_orientDet_radial_pos hA rfl hn3] at hnotA
    push Not at hnotA
    rcases hnotA with ⟨i, j, k, hij, hjk, hle⟩
    let p := radialOrderEquiv hA rfl hn3
    have hi0_ne : i.val ≠ 0 := fun hi0 ↦ by
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq] at hij hle
      exact (not_lt_of_ge hle)
        (orientDet_radialOrderEquiv_zero_pos_of_val_pos hA rfl hn3
          (by rw [Fin.lt_def] at hij; exact hij) hjk)
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0_ne
    let z : Fin A.card := ⟨0, by omega⟩
    have h0ij := orientDet_radialOrderEquiv_zero_pos_of_val_pos hA rfl hn3 hi_pos hij
    have h0jk := orientDet_radialOrderEquiv_zero_pos_of_val_pos hA rfl hn3 (lt_trans hi_pos hij) hjk
    have hij_ne : (p i).1 ≠ (p j).1 := fun h ↦ hij.ne (p.injective (Subtype.ext h))
    have hjk_ne : (p j).1 ≠ (p k).1 := fun h ↦ hjk.ne (p.injective (Subtype.ext h))
    have hik_ne : (p i).1 ≠ (p k).1 :=
      fun h ↦ (lt_trans hij hjk).ne (p.injective (Subtype.ext h))
    have hdet_ne := isInGeneralPosition_iff_orientDet_ne_zero.mp hA
      (p i).2 (p j).2 (p k).2 hij_ne hjk_ne hik_ne
    have hneg : orientDet (p i).1 (p j).1 (p k).1 < 0 := lt_of_le_of_ne hle hdet_ne
    have ht1 : tripleOrientation (p i).1 (p k).1 (p j).1 = 1 :=
      tripleOrientation_eq_one_iff.mpr (by rw [orientDet_swap_right]; linarith)
    have ht2 : tripleOrientation (p k).1 (p z).1 (p j).1 = 1 :=
      tripleOrientation_eq_one_iff.mpr
        (by have hc : orientDet (p k).1 (p z).1 (p j).1 = orientDet (p z).1 (p j).1 (p k).1 := by
              simp only [orientDet_eq]; ring
            rwa [hc])
    have ht3 : tripleOrientation (p z).1 (p i).1 (p j).1 = 1 :=
      tripleOrientation_eq_one_iff.mpr h0ij
    rcases hAB with ⟨γ, hγ | hγ⟩
    · have h_inj : ∀ {a b : Fin A.card}, a ≠ b → (γ (p a)).1 ≠ (γ (p b)).1 :=
        fun hab h ↦ hab (p.injective (γ.injective (Subtype.ext h)))
      have hzj : z ≠ j := fun h ↦ by
        have : 0 = j.val := congrArg Fin.val h; rw [Fin.lt_def] at hij; omega
      exact false_of_isInConvexPosition_of_orientDet_pos hBconv
        (γ (p z)).2 (γ (p i)).2 (γ (p k)).2 (γ (p j)).2
        (h_inj hzj) (h_inj hij.ne) (h_inj hjk.ne')
        (tripleOrientation_eq_one_iff.mp ((hγ (p i) (p k) (p j)).symm.trans ht1))
        (tripleOrientation_eq_one_iff.mp ((hγ (p k) (p z) (p j)).symm.trans ht2))
        (tripleOrientation_eq_one_iff.mp ((hγ (p z) (p i) (p j)).symm.trans ht3))
    · have h_inj : ∀ {a b : Fin A.card}, a ≠ b → (γ (p a)).1 ≠ (γ (p b)).1 :=
        fun hab h ↦ hab (p.injective (γ.injective (Subtype.ext h)))
      have hzj : z ≠ j := fun h ↦ by
        have : 0 = j.val := congrArg Fin.val h; rw [Fin.lt_def] at hij; omega
      have hq1 : orientDet (γ (p i)).1 (γ (p k)).1 (γ (p j)).1 < 0 := by
        apply tripleOrientation_eq_neg_one_iff.mp
        have h := hγ (p i) (p k) (p j)
        rw [ht1] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      have hq2 : orientDet (γ (p k)).1 (γ (p z)).1 (γ (p j)).1 < 0 := by
        apply tripleOrientation_eq_neg_one_iff.mp
        have h := hγ (p k) (p z) (p j)
        rw [ht2] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      have hq3 : orientDet (γ (p z)).1 (γ (p i)).1 (γ (p j)).1 < 0 := by
        apply tripleOrientation_eq_neg_one_iff.mp
        have h := hγ (p z) (p i) (p j)
        rw [ht3] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      refine false_of_isInConvexPosition_of_orientDet_pos hBconv
        (γ (p z)).2 (γ (p k)).2 (γ (p i)).2 (γ (p j)).2
        (h_inj hzj) (h_inj hjk.ne') (h_inj hij.ne) ?_ ?_ ?_
      · rw [orientDet_swap_left]; linarith
      · rw [orientDet_swap_left]; linarith
      · rw [orientDet_swap_left]; linarith
  · exact isInConvexPosition_of_card_le_two (by omega)

/-- Oriented order-type equivalence between general-position planar point sets preserves and
reflects convex position. -/
theorem SameOrientedOrderType.isInConvexPosition_iff
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q)
    (hPQ : SameOrientedOrderType P Q) :
    IsInConvexPosition P ↔ IsInConvexPosition Q :=
  hPQ.sameOrderType.isInConvexPosition_iff hP hQ

/-- A general-position planar point set `P` has the same oriented order type as `convexHexagon` if
and only if `P` has `6` elements and is in convex position. -/
theorem sameOrientedOrderType_convexHexagon_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) :
    SameOrientedOrderType P convexHexagon ↔ P.card = 6 ∧ IsInConvexPosition P := by
  refine ⟨fun h ↦ ⟨h.card_eq.trans card_convexHexagon,
      (h.isInConvexPosition_iff hP isInGeneralPosition_convexHexagon).mpr
        isInConvexPosition_convexHexagon⟩,
    fun ⟨hcard, hconv⟩ ↦
      sameOrientedOrderType_of_isInConvexPosition hP isInGeneralPosition_convexHexagon
        hconv isInConvexPosition_convexHexagon (hcard.trans card_convexHexagon.symm)⟩

/-- A general-position planar point set `P` has the same unoriented order type as `convexHexagon` if
and only if `P` has `6` elements and is in convex position. -/
theorem sameOrderType_convexHexagon_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) :
    SameOrderType P convexHexagon ↔ P.card = 6 ∧ IsInConvexPosition P := by
  rw [sameOrderType_convexHexagon_iff_sameOrientedOrderType,
    sameOrientedOrderType_convexHexagon_iff hP]

end ConvexPositionAndOrderTypes

end Papers.arxiv_2303_16700
