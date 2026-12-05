module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Matching on the Line (`arXiv:2310.12394`)

Core geometric definitions for Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`).

## Main definitions

* `ServerConfig`: ordered distinct server locations $s_1 < \dots < s_n$ on $\mathbb{R}$.
* `ServerConfig.UnitSeparated`: standing assumption that adjacent servers are at distance $\ge 1$.
* `adjPseudoDist`, `pseudoDist`: the pseudo-distance $pd(s_i, s_j) \in \mathbb{R}_{\ge 0}^\infty$
  clamped to $[Z/n^2, Z)$ with gaps $\ge Z$ mapped to $\infty$ (`main.tex:205-213`).
* `SameComp`: equivalence relation of lying in the same finite-pseudo-distance component.
* `harmonicRightProb`: the inverse-pseudo-distance right-assignment probability
  $R(s_L, x, s_R) = pd(x, s_L) / (pd(x, s_L) + pd(x, s_R))$.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Server configurations -/

/-- A configuration of `n` servers at strictly increasing locations on the real line. -/
@[ext]
public structure ServerConfig (n : ℕ) where
  /-- The real coordinate of each server. -/
  loc : Fin n → ℝ
  /-- Servers are indexed in strictly increasing coordinate order. -/
  strictMono : StrictMono loc

namespace ServerConfig

variable {n : ℕ}

/-- Standing assumption 1 (`main.tex:190`): adjacent servers are at distance at least `1`. -/
@[expose] public def UnitSeparated (S : ServerConfig n) : Prop :=
  ∀ i j : Fin n, i < j → 1 ≤ S.loc j - S.loc i

/-- Euclidean line distance between servers `i` and `j`. -/
@[expose] public def dist (S : ServerConfig n) (i j : Fin n) : ℝ :=
  |S.loc i - S.loc j|

/-- Line distance equals the absolute coordinate difference `|S.loc i - S.loc j|`. -/
public theorem dist_eq_abs_sub (S : ServerConfig n) (i j : Fin n) :
    S.dist i j = |S.loc i - S.loc j| := rfl

/-- Line distance from a server to itself is zero. -/
@[simp] public theorem dist_self (S : ServerConfig n) (i : Fin n) : S.dist i i = 0 := by
  simp [dist]

/-- Line distance is symmetric. -/
public theorem dist_comm (S : ServerConfig n) (i j : Fin n) : S.dist i j = S.dist j i :=
  abs_sub_comm (S.loc i) (S.loc j)

/-- Line distance is nonnegative. -/
public theorem dist_nonneg (S : ServerConfig n) (i j : Fin n) : 0 ≤ S.dist i j :=
  abs_nonneg _

/-- Line distance satisfies the triangle inequality. -/
public theorem dist_triangle (S : ServerConfig n) (i j k : Fin n) :
    S.dist i k ≤ S.dist i j + S.dist j k :=
  abs_sub_le (S.loc i) (S.loc j) (S.loc k)

/-- For `i ≤ j`, the line distance equals `S.loc j - S.loc i`. -/
public theorem dist_of_le (S : ServerConfig n) {i j : Fin n} (h : i ≤ j) :
    S.dist i j = S.loc j - S.loc i := by
  rw [dist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.strictMono.monotone h))]

/-- For `j ≤ i`, the line distance equals `S.loc i - S.loc j`. -/
public theorem dist_of_ge (S : ServerConfig n) {i j : Fin n} (h : j ≤ i) :
    S.dist i j = S.loc i - S.loc j := by
  rw [dist, abs_of_nonneg (sub_nonneg.mpr (S.strictMono.monotone h))]

/-- Distinct servers have strictly positive line distance. -/
public theorem dist_pos_of_ne (S : ServerConfig n) {i j : Fin n} (h : i ≠ j) :
    0 < S.dist i j :=
  abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ h (S.strictMono.injective heq)))

/-- Under `UnitSeparated`, distinct servers are at distance at least `1`. -/
public theorem one_le_dist_of_ne {S : ServerConfig n} (hsep : S.UnitSeparated)
    {i j : Fin n} (hne : i ≠ j) : 1 ≤ S.dist i j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [S.dist_of_le (le_of_lt hlt)]
    exact hsep i j hlt
  · rw [S.dist_of_ge (le_of_lt hgt)]
    exact hsep j i hgt

end ServerConfig

/-! ### Pseudo-distance (`main.tex:205-213`) -/

section PseudoDist

variable {n : ℕ}

/-- Pseudo-distance between adjacent servers `h` and `h + 1` for threshold `Z`
(`main.tex:205-209`): `∞` if the gap is at least `Z`, `Z / n^2` if at most `Z / n^2`,
and the true gap otherwise. -/
public noncomputable def adjPseudoDist (S : ServerConfig n) (Z : ℝ) (h : ℕ) : ℝ≥0∞ :=
  if hh : h + 1 < n then
    let gap := S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩
    if Z ≤ gap then ⊤ else ENNReal.ofReal (max gap (Z / (n : ℝ) ^ 2))
  else 0

/-- Pseudo-distance between arbitrary servers `i` and `j` (`main.tex:210-213`), obtained by
summing adjacent pseudo-distances along the interval between `min i j` and `max i j`. -/
public noncomputable def pseudoDist (S : ServerConfig n) (Z : ℝ) (i j : Fin n) : ℝ≥0∞ :=
  ∑ h ∈ Finset.Ico (min i.1 j.1) (max i.1 j.1), adjPseudoDist S Z h

/-- Evaluation of `adjPseudoDist` when the adjacent gap is strictly less than `Z`. -/
public theorem adjPseudoDist_eq_of_lt (S : ServerConfig n) (Z : ℝ) {h : ℕ} (hh : h + 1 < n)
    (hlt : S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ < Z) :
    adjPseudoDist S Z h =
      ENNReal.ofReal
        (max (S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩) (Z / (n : ℝ) ^ 2)) := by
  simp [adjPseudoDist, hh, not_le.mpr hlt]

/-- Evaluation of `adjPseudoDist` when the adjacent gap is at least `Z`. -/
public theorem adjPseudoDist_eq_top_of_ge (S : ServerConfig n) (Z : ℝ) {h : ℕ} (hh : h + 1 < n)
    (hge : Z ≤ S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩) :
    adjPseudoDist S Z h = ⊤ := by
  simp [adjPseudoDist, hh, hge]

/-- Pseudo-distance from a server to itself is zero. -/
@[simp] public theorem pseudoDist_self (S : ServerConfig n) (Z : ℝ) (i : Fin n) :
    pseudoDist S Z i i = 0 := by
  simp [pseudoDist]

/-- Pseudo-distance is symmetric. -/
public theorem pseudoDist_comm (S : ServerConfig n) (Z : ℝ) (i j : Fin n) :
    pseudoDist S Z i j = pseudoDist S Z j i := by
  simp only [pseudoDist, min_comm, max_comm]

/-- Pseudo-distance for `i ≤ j` as a direct `Ico` sum. -/
public theorem pseudoDist_of_le (S : ServerConfig n) (Z : ℝ) {i j : Fin n} (h : i ≤ j) :
    pseudoDist S Z i j = ∑ k ∈ Finset.Ico i.1 j.1, adjPseudoDist S Z k := by
  have hle : i.1 ≤ j.1 := h
  simp [pseudoDist, min_eq_left hle, max_eq_right hle]

/-- Pseudo-distance is additive along ordered triples `i ≤ k ≤ j`. -/
public theorem pseudoDist_add (S : ServerConfig n) (Z : ℝ) {i k j : Fin n}
    (hik : i ≤ k) (hkj : k ≤ j) :
    pseudoDist S Z i k + pseudoDist S Z k j = pseudoDist S Z i j := by
  rw [pseudoDist_of_le S Z hik, pseudoDist_of_le S Z hkj,
    pseudoDist_of_le S Z (le_trans hik hkj)]
  exact Finset.sum_Ico_consecutive _ hik hkj

/-- Pseudo-distance from `i` is non-decreasing as the right endpoint moves right. -/
public theorem pseudoDist_mono_right (S : ServerConfig n) (Z : ℝ) {i j k : Fin n}
    (hij : i ≤ j) (hjk : j ≤ k) :
    pseudoDist S Z i j ≤ pseudoDist S Z i k := by
  rw [← pseudoDist_add S Z hij hjk]
  exact le_self_add

/-- Pseudo-distance to `k` is non-increasing as the left endpoint moves right. -/
public theorem pseudoDist_mono_left (S : ServerConfig n) (Z : ℝ) {i j k : Fin n}
    (hij : i ≤ j) (hjk : j ≤ k) :
    pseudoDist S Z j k ≤ pseudoDist S Z i k := by
  rw [← pseudoDist_add S Z hij hjk]
  exact le_add_self

/-- Adjacent pseudo-distance is finite iff the gap is strictly less than `Z`. -/
public theorem adjPseudoDist_ne_top_iff (S : ServerConfig n) (Z : ℝ) {h : ℕ}
    (hh : h + 1 < n) :
    adjPseudoDist S Z h ≠ ⊤ ↔ S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ < Z := by
  simp only [adjPseudoDist, hh, ↓reduceDIte]
  split_ifs with hge
  · exact ⟨fun htop ↦ (htop rfl).elim, fun hlt ↦ (not_lt.mpr hge hlt).elim⟩
  · exact ⟨fun _ ↦ not_le.mp hge, fun _ ↦ ENNReal.ofReal_ne_top⟩

/-- Pseudo-distance between `i` and `j` is finite iff every intermediate adjacent gap is `< Z`. -/
public theorem pseudoDist_ne_top_iff (S : ServerConfig n) (Z : ℝ) (i j : Fin n) :
    pseudoDist S Z i j ≠ ⊤ ↔
      ∀ h : ℕ, (hh : h + 1 < n) → min i.1 j.1 ≤ h → h < max i.1 j.1 →
        S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ < Z := by
  rw [pseudoDist, ENNReal.sum_ne_top]
  constructor
  · intro h hidx hh hmin hmax
    exact (adjPseudoDist_ne_top_iff S Z hh).mp (h hidx (Finset.mem_Ico.mpr ⟨hmin, hmax⟩))
  · intro h hidx hmem
    rcases Finset.mem_Ico.mp hmem with ⟨hmin, hmax⟩
    have hh : hidx + 1 < n := by
      have : max i.1 j.1 < n := max_lt i.2 j.2
      omega
    exact (adjPseudoDist_ne_top_iff S Z hh).mpr (h hidx hh hmin hmax)

/-- Adjacent pseudo-distance dominates the true adjacent gap. -/
public theorem ofReal_gap_le_adjPseudoDist (S : ServerConfig n) (Z : ℝ) {h : ℕ}
    (hh : h + 1 < n) :
    ENNReal.ofReal (S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩) ≤
      adjPseudoDist S Z h := by
  simp only [adjPseudoDist, hh, ↓reduceDIte]
  split_ifs
  · exact le_top
  · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Telescoping sum of adjacent server gaps along `[a, b]`. -/
private theorem loc_sub_eq_sum_gaps (S : ServerConfig n) {a b : Fin n} (hab : a ≤ b) :
    S.loc b - S.loc a =
      ∑ h ∈ Finset.Ico a.1 b.1,
        (if hh : h + 1 < n then
          S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩
        else 0) := by
  have haux : ∀ k : ℕ, (hk : a.1 + k < n) →
      S.loc ⟨a.1 + k, hk⟩ - S.loc a =
        ∑ h ∈ Finset.Ico a.1 (a.1 + k),
          (if hh : h + 1 < n then
            S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩
          else 0) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : a.1 + k < n := Nat.lt_of_succ_lt hk
      have hsucc : a.1 + (k + 1) = (a.1 + k) + 1 := by omega
      have hloc : S.loc ⟨a.1 + (k + 1), hk⟩ = S.loc ⟨(a.1 + k) + 1, hsucc ▸ hk⟩ := by
        congr 1
      rw [hloc]
      simp only [hsucc, Finset.sum_Ico_succ_top (Nat.le_add_right a.1 k),
        show (a.1 + k) + 1 < n from hsucc ▸ hk, ↓reduceDIte]
      linarith [ih hk']
  have hb : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le hab
  have hres := haux (b.1 - a.1) (by omega)
  have hlocb : S.loc ⟨a.1 + (b.1 - a.1), by omega⟩ = S.loc b := by
    congr 1; exact Fin.ext hb
  rwa [hlocb, hb] at hres

/-- Pseudo-distance dominates the Euclidean line distance. -/
public theorem ofReal_dist_le_pseudoDist (S : ServerConfig n) (Z : ℝ) (i j : Fin n) :
    ENNReal.ofReal (S.dist i j) ≤ pseudoDist S Z i j := by
  suffices hmain : ∀ a b : Fin n, a ≤ b →
      ENNReal.ofReal (S.loc b - S.loc a) ≤ ∑ h ∈ Finset.Ico a.1 b.1, adjPseudoDist S Z h by
    rcases le_total i j with hij | hji
    · rw [S.dist_of_le hij, pseudoDist_of_le S Z hij]
      exact hmain i j hij
    · rw [S.dist_comm, S.dist_of_le hji, pseudoDist_comm, pseudoDist_of_le S Z hji]
      exact hmain j i hji
  intro a b hab
  rw [loc_sub_eq_sum_gaps S hab]
  have hnn : ∀ h ∈ Finset.Ico a.1 b.1,
      0 ≤ (if hh : h + 1 < n then
        S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩
      else 0) := by
    intro h hmem
    have hh : h + 1 < n := by
      have := (Finset.mem_Ico.mp hmem).2
      omega
    simp only [hh, ↓reduceDIte]
    exact sub_nonneg.mpr (S.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ h)))
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_le_sum fun h hmem ↦ ?_
  have hh : h + 1 < n := by
    have := (Finset.mem_Ico.mp hmem).2
    omega
  simp only [hh, ↓reduceDIte]
  exact ofReal_gap_le_adjPseudoDist S Z hh

/-- When `pseudoDist S Z i j` is finite, its real value is at least `S.dist i j`. -/
public theorem dist_le_pseudoDist_toReal (S : ServerConfig n) (Z : ℝ) {i j : Fin n}
    (hfin : pseudoDist S Z i j ≠ ⊤) :
    S.dist i j ≤ (pseudoDist S Z i j).toReal := by
  have hle := ofReal_dist_le_pseudoDist S Z i j
  have := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (S.dist_nonneg i j)] at this

/-- When `pseudoDist S Z i j` is finite and `0 ≤ Z`, its real value exceeds `S.dist i j` by at
most `(max i j - min i j) * (Z / n^2)`. -/
public theorem pseudoDist_toReal_le (S : ServerConfig n) {Z : ℝ} (hZ : 0 ≤ Z) {i j : Fin n}
    (hfin : pseudoDist S Z i j ≠ ⊤) :
    (pseudoDist S Z i j).toReal ≤
      S.dist i j + ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * (Z / (n : ℝ) ^ 2) := by
  suffices hmain : ∀ a b : Fin n, a ≤ b → pseudoDist S Z a b ≠ ⊤ →
      (pseudoDist S Z a b).toReal ≤
        (S.loc b - S.loc a) + ((b.1 - a.1 : ℕ) : ℝ) * (Z / (n : ℝ) ^ 2) by
    rcases le_total i j with hij | hji
    · have h1 : min i.1 j.1 = i.1 := min_eq_left hij
      have h2 : max i.1 j.1 = j.1 := max_eq_right hij
      rw [h1, h2, S.dist_of_le hij]
      exact hmain i j hij hfin
    · have h1 : min i.1 j.1 = j.1 := min_eq_right hji
      have h2 : max i.1 j.1 = i.1 := max_eq_left hji
      rw [h1, h2, S.dist_comm, S.dist_of_le hji, pseudoDist_comm]
      exact hmain j i hji (by rwa [pseudoDist_comm])
  intro a b hab hfin'
  rw [pseudoDist_of_le S Z hab] at hfin' ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hfin')]
  have hcard : ((b.1 - a.1 : ℕ) : ℝ) * (Z / (n : ℝ) ^ 2) =
      ∑ _h ∈ Finset.Ico a.1 b.1, (Z / (n : ℝ) ^ 2) := by
    simp [Nat.card_Ico]
  rw [loc_sub_eq_sum_gaps S hab, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h hmem ↦ ?_
  have hh : h + 1 < n := by
    have := (Finset.mem_Ico.mp hmem).2
    omega
  have hne : adjPseudoDist S Z h ≠ ⊤ := ENNReal.sum_ne_top.mp hfin' h hmem
  have hlt : S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ < Z :=
    (adjPseudoDist_ne_top_iff S Z hh).mp hne
  have hgap_nn : 0 ≤ S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ :=
    sub_nonneg.mpr (S.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ h)))
  have hmin_nn : 0 ≤ Z / (n : ℝ) ^ 2 := by positivity
  simp only [adjPseudoDist, hh, ↓reduceDIte, not_le.mpr hlt, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (le_max_of_le_left hgap_nn)]
  exact max_le (le_add_of_nonneg_right hmin_nn) (le_add_of_nonneg_left hgap_nn)

/-- Finite adjacent pseudo-distance is bounded above by `Z` when `0 < Z` and `1 ≤ n`. -/
public theorem adjPseudoDist_toReal_le_Z (S : ServerConfig n) {Z : ℝ} (hZ : 0 ≤ Z) {h : ℕ}
    (hh : h + 1 < n) (hfin : adjPseudoDist S Z h ≠ ⊤) :
    (adjPseudoDist S Z h).toReal ≤ Z := by
  have hlt : S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ < Z :=
    (adjPseudoDist_ne_top_iff S Z hh).mp hfin
  have hgap_nn : 0 ≤ S.loc ⟨h + 1, hh⟩ - S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ :=
    sub_nonneg.mpr (S.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ h)))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : 1 ≤ n := by omega
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    nlinarith
  have hdiv : Z / (n : ℝ) ^ 2 ≤ Z := div_le_self hZ hn1
  simp only [adjPseudoDist, hh, ↓reduceDIte, not_le.mpr hlt, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (le_max_of_le_left hgap_nn)]
  exact max_le (le_of_lt hlt) hdiv

/-- Any finite pseudo-distance between servers in `S` is at most `n * Z`. -/
public theorem pseudoDist_toReal_le_mul_Z (S : ServerConfig n) {Z : ℝ} (hZ : 0 ≤ Z)
    {i j : Fin n} (hfin : pseudoDist S Z i j ≠ ⊤) :
    (pseudoDist S Z i j).toReal ≤ (n : ℝ) * Z := by
  rw [pseudoDist] at hfin ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hfin)]
  calc ∑ h ∈ Finset.Ico (min i.1 j.1) (max i.1 j.1), (adjPseudoDist S Z h).toReal
      ≤ ∑ _h ∈ Finset.Ico (min i.1 j.1) (max i.1 j.1), Z := by
        refine Finset.sum_le_sum fun h hmem ↦ ?_
        have hh : h + 1 < n := by
          have : max i.1 j.1 < n := max_lt i.2 j.2
          have := (Finset.mem_Ico.mp hmem).2
          omega
        exact adjPseudoDist_toReal_le_Z S hZ hh (ENNReal.sum_ne_top.mp hfin h hmem)
    _ = ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * Z := by simp [Nat.card_Ico]
    _ ≤ (n : ℝ) * Z := by
        have hle : max i.1 j.1 - min i.1 j.1 ≤ n := by
          have : max i.1 j.1 < n := max_lt i.2 j.2
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hZ

/-- Lower bound on adjacent pseudo-distance. -/
public theorem ofReal_minGap_le_adjPseudoDist (S : ServerConfig n) {Z : ℝ} {h : ℕ}
    (hh : h + 1 < n) :
    ENNReal.ofReal (Z / (n : ℝ) ^ 2) ≤ adjPseudoDist S Z h := by
  simp only [adjPseudoDist, hh, ↓reduceDIte]
  split_ifs
  · exact le_top
  · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Distinct servers have pseudo-distance at least `Z / n^2`. -/
public theorem ofReal_minGap_le_pseudoDist (S : ServerConfig n) (Z : ℝ) {i j : Fin n}
    (hne : i ≠ j) :
    ENNReal.ofReal (Z / (n : ℝ) ^ 2) ≤ pseudoDist S Z i j := by
  have hlt : min i.1 j.1 < max i.1 j.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · simpa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using h
    · simpa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] using h
  have hmem : min i.1 j.1 ∈ Finset.Ico (min i.1 j.1) (max i.1 j.1) :=
    Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hh : min i.1 j.1 + 1 < n := by
    have : max i.1 j.1 < n := max_lt i.2 j.2
    omega
  calc ENNReal.ofReal (Z / (n : ℝ) ^ 2)
      ≤ adjPseudoDist S Z (min i.1 j.1) := ofReal_minGap_le_adjPseudoDist S hh
    _ ≤ pseudoDist S Z i j := Finset.single_le_sum (fun _ _ ↦ bot_le) hmem

/-- Distinct servers have strictly positive pseudo-distance when `0 < Z`. -/
public theorem pseudoDist_pos_of_ne (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) {i j : Fin n}
    (hne : i ≠ j) : 0 < pseudoDist S Z i j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
  have hpos : 0 < Z / (n : ℝ) ^ 2 := by positivity
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) (ofReal_minGap_le_pseudoDist S Z hne)

/-- If `S.dist i j < Z`, then `i` and `j` lie in the same finite-pseudo-distance component. -/
public theorem pseudoDist_ne_top_of_dist_lt (S : ServerConfig n) {Z : ℝ} {i j : Fin n}
    (hdist : S.dist i j < Z) : pseudoDist S Z i j ≠ ⊤ := by
  rw [pseudoDist_ne_top_iff]
  intro h hh hmin hmax
  have hlo : S.loc ⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩ ≤
      S.loc ⟨h, Nat.lt_of_succ_lt hh⟩ :=
    S.strictMono.monotone (Fin.mk_le_mk.mpr hmin)
  have hhi : S.loc ⟨h + 1, hh⟩ ≤ S.loc ⟨max i.1 j.1, max_lt i.2 j.2⟩ :=
    S.strictMono.monotone (Fin.mk_le_mk.mpr hmax)
  have hspan :
      S.loc ⟨max i.1 j.1, max_lt i.2 j.2⟩ -
        S.loc ⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩ =
      S.dist i j := by
    rcases le_total i j with hij | hji
    · rw [S.dist_of_le hij]
      have h1 : (⟨max i.1 j.1, max_lt i.2 j.2⟩ : Fin n) = j :=
        Fin.ext (max_eq_right hij)
      have h2 : (⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩ : Fin n) = i :=
        Fin.ext (min_eq_left hij)
      rw [h1, h2]
    · rw [S.dist_comm, S.dist_of_le hji]
      have h1 : (⟨max i.1 j.1, max_lt i.2 j.2⟩ : Fin n) = i :=
        Fin.ext (max_eq_left hji)
      have h2 : (⟨min i.1 j.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩ : Fin n) = j :=
        Fin.ext (min_eq_right hji)
      rw [h1, h2]
  linarith

/-- Two servers belong to the same connected component at threshold `Z` iff their pseudo-distance
is finite. -/
public def SameComp (S : ServerConfig n) (Z : ℝ) (i j : Fin n) : Prop :=
  pseudoDist S Z i j ≠ ⊤

/-- Characterization of `SameComp` as finiteness of `pseudoDist`. -/
public theorem sameComp_iff (S : ServerConfig n) (Z : ℝ) (i j : Fin n) :
    SameComp S Z i j ↔ pseudoDist S Z i j ≠ ⊤ := Iff.rfl

/-- `SameComp` is reflexive. -/
public theorem sameComp_refl (S : ServerConfig n) (Z : ℝ) (i : Fin n) :
    SameComp S Z i i := by
  simp [SameComp]

/-- `SameComp` is symmetric. -/
public theorem sameComp_symm (S : ServerConfig n) (Z : ℝ) {i j : Fin n}
    (h : SameComp S Z i j) : SameComp S Z j i := by
  simpa [SameComp, pseudoDist_comm] using h

/-- `SameComp` is transitive. -/
public theorem sameComp_trans (S : ServerConfig n) (Z : ℝ) {i j k : Fin n}
    (hij : SameComp S Z i j) (hjk : SameComp S Z j k) : SameComp S Z i k := by
  rw [SameComp, pseudoDist_ne_top_iff] at hij hjk ⊢
  intro h hh hmin hmax
  by_cases hj : h < j.1
  · rcases lt_or_ge h i.1 with hi | hi
    · exact hjk h hh (by omega) (by omega)
    · exact hij h hh (by omega) (by omega)
  · rcases lt_or_ge h k.1 with hk | hk
    · exact hjk h hh (by omega) (by omega)
    · exact hij h hh (by omega) (by omega)

/-- Components are order-convex intervals of `Fin n`. -/
public theorem sameComp_of_between (S : ServerConfig n) (Z : ℝ) {i k j : Fin n}
    (hik : i ≤ k) (hkj : k ≤ j) (h : SameComp S Z i j) :
    SameComp S Z i k ∧ SameComp S Z k j := by
  rw [SameComp, ← pseudoDist_add S Z hik hkj, ENNReal.add_ne_top] at h
  exact h

end PseudoDist

/-! ### Harmonic right-assignment probability -/

section HarmonicProb

/-- Right-assignment probability `R(s_L, x, s_R) = dL / (dL + dR)` for extended pseudo-distances
`dL = pd(s_L, x)` and `dR = pd(x, s_R)`, handling `∞` components cleanly (`⊤ / (⊤ + finite) = 1`,
`finite / (finite + ⊤) = 0`). -/
public noncomputable def harmonicRightProb (dL dR : ℝ≥0∞) : ℝ :=
  if dL = ⊤ then
    if dR = ⊤ then 0 else 1
  else if dR = ⊤ then 0
  else if dL.toReal + dR.toReal = 0 then 0
  else dL.toReal / (dL.toReal + dR.toReal)

/-- `harmonicRightProb` is always nonnegative. -/
public theorem harmonicRightProb_nonneg (dL dR : ℝ≥0∞) :
    0 ≤ harmonicRightProb dL dR := by
  unfold harmonicRightProb
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl
  · exact div_nonneg ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- `harmonicRightProb` is always at most `1`. -/
public theorem harmonicRightProb_le_one (dL dR : ℝ≥0∞) :
    harmonicRightProb dL dR ≤ 1 := by
  unfold harmonicRightProb
  split_ifs with h1 h2 h3 h4
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one
  · have hsum : 0 < dL.toReal + dR.toReal :=
      lt_of_le_of_ne (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm h4)
    exact (div_le_one hsum).mpr (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- Formula for `harmonicRightProb` when both pseudo-distances are finite and positive. -/
public theorem harmonicRightProb_eq_div {dL dR : ℝ≥0∞} (hL0 : 0 < dL) (hLtop : dL ≠ ⊤)
    (hR0 : 0 < dR) (hRtop : dR ≠ ⊤) :
    harmonicRightProb dL dR = dL.toReal / (dL.toReal + dR.toReal) := by
  have hLpos : 0 < dL.toReal := ENNReal.toReal_pos (ne_of_gt hL0) hLtop
  have hRpos : 0 < dR.toReal := ENNReal.toReal_pos (ne_of_gt hR0) hRtop
  have hne : dL.toReal + dR.toReal ≠ 0 := ne_of_gt (add_pos hLpos hRpos)
  simp [harmonicRightProb, hLtop, hRtop, hne]

/-- If the right pseudo-distance is `∞` and the left is finite, the right probability is `0`. -/
public theorem harmonicRightProb_top_right {dL : ℝ≥0∞} (hLtop : dL ≠ ⊤) :
    harmonicRightProb dL ⊤ = 0 := by
  simp [harmonicRightProb, hLtop]

/-- If the left pseudo-distance is `∞` and the right is finite, the right probability is `1`. -/
public theorem harmonicRightProb_top_left {dR : ℝ≥0∞} (hRtop : dR ≠ ⊤) :
    harmonicRightProb ⊤ dR = 1 := by
  simp [harmonicRightProb, hRtop]

/-- If both pseudo-distances are `∞`, `harmonicRightProb ⊤ ⊤ = 0`. -/
@[simp] public theorem harmonicRightProb_top_top : harmonicRightProb ⊤ ⊤ = 0 := by
  simp [harmonicRightProb]

/-- Monotonicity of `harmonicRightProb`: increasing `dL` and decreasing `dR` cannot decrease
the probability of going right, provided `(dL₁, dR₁) ≠ (⊤, ⊤)` and distances are positive. -/
public theorem harmonicRightProb_mono {dL₁ dR₁ dL₂ dR₂ : ℝ≥0∞}
    (hL : dL₁ ≤ dL₂) (hR : dR₂ ≤ dR₁)
    (hL₁0 : 0 < dL₁) (hR₂0 : 0 < dR₂)
    (hfin₁ : dL₁ ≠ ⊤ ∨ dR₁ ≠ ⊤) :
    harmonicRightProb dL₁ dR₁ ≤ harmonicRightProb dL₂ dR₂ := by
  by_cases hL₁t : dL₁ = ⊤
  · have hL₂t : dL₂ = ⊤ := top_unique (hL₁t ▸ hL)
    have hR₁nt : dR₁ ≠ ⊤ := hfin₁.resolve_left (not_not.mpr hL₁t)
    have hR₂nt : dR₂ ≠ ⊤ := ne_top_of_le_ne_top hR₁nt hR
    rw [hL₁t, hL₂t, harmonicRightProb_top_left hR₁nt, harmonicRightProb_top_left hR₂nt]
  · by_cases hR₁t : dR₁ = ⊤
    · rw [hR₁t, harmonicRightProb_top_right hL₁t]
      exact harmonicRightProb_nonneg _ _
    · have hR₂nt : dR₂ ≠ ⊤ := ne_top_of_le_ne_top hR₁t hR
      by_cases hL₂t : dL₂ = ⊤
      · rw [hL₂t, harmonicRightProb_top_left hR₂nt]
        exact harmonicRightProb_le_one _ _
      · have hL₂0 : 0 < dL₂ := lt_of_lt_of_le hL₁0 hL
        have hR₁0 : 0 < dR₁ := lt_of_lt_of_le hR₂0 hR
        rw [harmonicRightProb_eq_div hL₁0 hL₁t hR₁0 hR₁t,
          harmonicRightProb_eq_div hL₂0 hL₂t hR₂0 hR₂nt]
        have hL₁p : 0 < dL₁.toReal := ENNReal.toReal_pos (ne_of_gt hL₁0) hL₁t
        have hR₁p : 0 < dR₁.toReal := ENNReal.toReal_pos (ne_of_gt hR₁0) hR₁t
        have hL₂p : 0 < dL₂.toReal := ENNReal.toReal_pos (ne_of_gt hL₂0) hL₂t
        have hR₂p : 0 < dR₂.toReal := ENNReal.toReal_pos (ne_of_gt hR₂0) hR₂nt
        have hLr : dL₁.toReal ≤ dL₂.toReal := ENNReal.toReal_mono hL₂t hL
        have hRr : dR₂.toReal ≤ dR₁.toReal := ENNReal.toReal_mono hR₁t hR
        rw [div_le_div_iff₀ (add_pos hL₁p hR₁p) (add_pos hL₂p hR₂p)]
        nlinarith

end HarmonicProb

end Papers.arxiv_2310_12394
