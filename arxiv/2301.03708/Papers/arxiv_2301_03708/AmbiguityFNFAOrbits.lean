module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Papers.arxiv_2301_03708.MatrixSemigroup
public import Papers.arxiv_2301_03708.AmbiguityFNFAConstruction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbit Decomposition and Good-Block Deficit for FNFAs on `hsLanguage`

Constructs the finite-monoid idempotent `e_*`, the surviving SCC permutation groups `G_C`, and
their orbit decompositions for any trimmed FNFA recognizing `hsLanguage m k`.

The main exported theorem `exists_hs_orbit_family` packages the orbits into a bilinear family
whose weights sum to at most `|σ|`, are bounded above by `card i`, hit `card i` on every bad
block, and drop to at most `card i - 1` on every good block (via `not_ida_of_isFNFA`).
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Boolean Reachability Monoid and Idempotent Fixed-Point Factorization -/

section BoolReach

private structure BoolMat (σ : Type*) where
  val : σ → σ → Bool

private instance instFiniteBoolMat {σ : Type*} [Finite σ] : Finite (BoolMat σ) :=
  Finite.of_injective BoolMat.val fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl

private def boolMatMul {σ : Type*} [Fintype σ] (A B : BoolMat σ) : BoolMat σ :=
  ⟨fun i j => decide (∃ k : σ, A.val i k = true ∧ B.val k j = true)⟩

private def boolMatOne {σ : Type*} [DecidableEq σ] : BoolMat σ :=
  ⟨fun i j => decide (i = j)⟩

private theorem boolMat_ext {σ : Type*} {A B : BoolMat σ}
    (h : ∀ i j, A.val i j = B.val i j) : A = B := by
  cases A; cases B; congr; funext i j; exact h i j

private instance instMonoidBoolMat {σ : Type*} [Fintype σ] [DecidableEq σ] :
    Monoid (BoolMat σ) where
  mul := boolMatMul
  one := boolMatOne
  mul_assoc A B C := boolMat_ext fun i j => by
    rw [Bool.eq_iff_iff]; change (boolMatMul (boolMatMul A B) C).val i j = true ↔
      (boolMatMul A (boolMatMul B C)).val i j = true
    simp only [boolMatMul, decide_eq_true_eq]
    exact ⟨fun ⟨k, ⟨l, h1, h2⟩, h3⟩ => ⟨l, h1, k, h2, h3⟩,
      fun ⟨l, h1, k, h2, h3⟩ => ⟨k, ⟨l, h1, h2⟩, h3⟩⟩
  one_mul A := boolMat_ext fun i j => by
    rw [Bool.eq_iff_iff]; change (boolMatMul boolMatOne A).val i j = true ↔ _
    simp only [boolMatMul, boolMatOne, decide_eq_true_eq]
    exact ⟨fun ⟨_, h, hA⟩ => h ▸ hA, fun hA => ⟨i, rfl, hA⟩⟩
  mul_one A := boolMat_ext fun i j => by
    rw [Bool.eq_iff_iff]; change (boolMatMul A boolMatOne).val i j = true ↔ _
    simp only [boolMatMul, boolMatOne, decide_eq_true_eq]
    exact ⟨fun ⟨_, hA, h⟩ => h ▸ hA, fun hA => ⟨j, hA, rfl⟩⟩

private noncomputable def reachMat {α σ : Type*} (M : NFA α σ) (w : List α) : BoolMat σ := by
  classical
  exact ⟨fun p q => decide (Nonempty (M.Path p q w))⟩

private theorem reachMat_apply_eq_true {α σ : Type*} (M : NFA α σ) (w : List α) (p q : σ) :
    (reachMat M w).val p q = true ↔ Nonempty (M.Path p q w) := by
  classical
  simp [reachMat]

private theorem reachMat_nil {α σ : Type*} [DecidableEq σ] (M : NFA α σ) :
    reachMat M [] = boolMatOne := by
  apply boolMat_ext; intro p q
  rw [Bool.eq_iff_iff, reachMat_apply_eq_true]
  simp only [boolMatOne, decide_eq_true_eq]
  constructor
  · rintro ⟨path⟩; cases path; rfl
  · rintro rfl; exact ⟨NFA.Path.nil p⟩

private theorem reachMat_append {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) (x y : List α) :
    reachMat M (x ++ y) = reachMat M x * reachMat M y := by
  apply boolMat_ext; intro p q
  rw [Bool.eq_iff_iff, reachMat_apply_eq_true]
  change _ ↔ (boolMatMul (reachMat M x) (reachMat M y)).val p q = true
  simp only [boolMatMul, decide_eq_true_eq, reachMat_apply_eq_true]
  constructor
  · rintro ⟨path⟩
    have hmem : q ∈ M.evalFrom {p} (x ++ y) := NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨path⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hmem
    obtain ⟨r, hr, hrq⟩ := hmem
    exact ⟨r, NFA.mem_evalFrom_iff_nonempty_path.mp hr, NFA.mem_evalFrom_iff_nonempty_path.mp hrq⟩
  · rintro ⟨r, ⟨p1⟩, ⟨p2⟩⟩
    exact ⟨pathAppend p1 p2⟩

private theorem reachMat_repeatWord {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) (k : ℕ) (w : List α) :
    reachMat M (repeatWord k w) = reachMat M w ^ k := by
  induction k with
  | zero => rw [repeatWord_zero, pow_zero]; exact reachMat_nil M
  | succ k ih => rw [repeatWord_succ, reachMat_append, ih, pow_succ']

/-- If `reachMat M e` is idempotent, every path on `e` factors through a fixed point `p →^e p`. -/
private theorem exists_fixed_point_of_reachMat_idem {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) {e : List α} (hidem : reachMat M e * reachMat M e = reachMat M e)
    {x y : σ} (hxy : Nonempty (M.Path x y e)) :
    ∃ p : σ, Nonempty (M.Path x p e) ∧ Nonempty (M.Path p p e) ∧ Nonempty (M.Path p y e) := by
  have hpow : ∀ m : ℕ, 1 ≤ m → reachMat M e ^ m = reachMat M e := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => rw [pow_succ, ih, hidem]
  have hrep : ∀ m : ℕ, 1 ≤ m → ∀ a b : σ,
      Nonempty (M.Path a b (repeatWord m e)) ↔ Nonempty (M.Path a b e) := by
    intro m hm a b
    rw [← reachMat_apply_eq_true, reachMat_repeatWord, hpow m hm, reachMat_apply_eq_true]
  set s := Fintype.card σ
  have hchain : ∀ (m : ℕ) (a b : σ), Nonempty (M.Path a b (repeatWord m e)) →
      ∃ q : Fin (m + 1) → σ, q 0 = a ∧ q ⟨m, by omega⟩ = b ∧
        ∀ i : Fin m, Nonempty (M.Path (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩) e) := by
    intro m
    induction m with
    | zero =>
      intro a b ⟨p⟩
      rw [repeatWord_zero] at p; cases p
      exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro a b hpath
      rw [repeatWord_succ, ← reachMat_apply_eq_true, reachMat_append] at hpath
      change (boolMatMul (reachMat M e) (reachMat M (repeatWord m e))).val a b = true at hpath
      simp only [boolMatMul, decide_eq_true_eq, reachMat_apply_eq_true] at hpath
      obtain ⟨r, har, hrb⟩ := hpath
      obtain ⟨q, hq0, hqm, hstep⟩ := ih r b hrb
      refine ⟨Fin.cons a q, rfl, ?_, fun i => ?_⟩
      · have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.succ ⟨m, by omega⟩ := rfl
        rw [hlast, Fin.cons_succ, hqm]
      · rcases i with ⟨_ | i', hi'⟩
        · simpa [hq0] using har
        · exact hstep ⟨i', by omega⟩
  obtain ⟨q, hq0, hqs, hstep⟩ :=
    hchain (s + 1) x y ((hrep (s + 1) (by omega) x y).mpr hxy)
  have hreach_seg : ∀ (i d : ℕ) (hid : i + d ≤ s + 1),
      Nonempty (M.Path (q ⟨i, by omega⟩) (q ⟨i + d, by omega⟩) (repeatWord d e)) := by
    intro i d
    induction d with
    | zero => intro _; rw [repeatWord_zero]; exact ⟨NFA.Path.nil _⟩
    | succ d ih =>
      intro hid; rw [repeatWord_succ']
      obtain ⟨p1⟩ := ih (by omega); obtain ⟨p2⟩ := hstep ⟨i + d, by omega⟩
      exact ⟨pathAppend p1 p2⟩
  have hlt : Fintype.card σ < Fintype.card (Fin (s + 2)) := by simp [s]
  obtain ⟨u, v, huv, hquv⟩ := Fintype.exists_ne_map_eq_of_card_lt q hlt
  have hpair : ∃ i j : Fin (s + 2), i.1 < j.1 ∧ q i = q j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
    · exact ⟨u, v, h, hquv⟩
    · exact ⟨v, u, h, hquv.symm⟩
  obtain ⟨i, j, hij, hqij⟩ := hpair
  have hloop_ij : Nonempty (M.Path (q i) (q i) e) := by
    have h1 := hreach_seg i.1 (j.1 - i.1) (by omega)
    rw [show (⟨i.1, by omega⟩ : Fin (s + 2)) = i from Fin.ext rfl,
      show (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (s + 2)) = j from Fin.ext (by dsimp only; omega),
      ← hqij] at h1
    exact (hrep (j.1 - i.1) (by omega) (q i) (q i)).mp h1
  refine ⟨q i, ?_, hloop_ij, ?_⟩
  · by_cases hi0 : i.1 = 0
    · simpa [show q i = x by rw [show i = 0 from Fin.ext hi0, hq0]] using hloop_ij
    · have h1 := hreach_seg 0 i.1 (by omega)
      rw [show (⟨0, by omega⟩ : Fin (s + 2)) = 0 from Fin.ext rfl,
        show (⟨0 + i.1, by omega⟩ : Fin (s + 2)) = i from Fin.ext (by dsimp only; omega), hq0] at h1
      exact (hrep i.1 (by omega) x (q i)).mp h1
  · by_cases hjs : j.1 = s + 1
    · simpa [hqij.trans (show q j = y by rw [show j = ⟨s + 1, by omega⟩ from Fin.ext hjs, hqs])]
        using hloop_ij
    · have h1 := hreach_seg j.1 (s + 1 - j.1) (by omega)
      rw [show (⟨j.1, by omega⟩ : Fin (s + 2)) = j from Fin.ext rfl,
        show (⟨j.1 + (s + 1 - j.1), by omega⟩ : Fin (s + 2)) = ⟨s + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega), ← hqij, hqs] at h1
      exact (hrep (s + 1 - j.1) (by omega) (q i) y).mp h1

end BoolReach

/-! ## 2. Permutation Matrices, Orbits, and Orbit-Sum Algebra -/

section PermOrbits

/-- Universe-polymorphic rank bound `P.rank ≤ Fintype.card R`. -/
private theorem matrix_rank_le_card {R : Type*} [Fintype R] (P : Matrix R R ℚ) :
    P.rank ≤ Fintype.card R := by
  calc P.rank = Module.finrank ℚ (LinearMap.range P.mulVecLin) := rfl
    _ ≤ Module.finrank ℚ (R → ℚ) := Submodule.finrank_le _
    _ = Fintype.card R := Module.finrank_pi ℚ

private def matToBool {ι : Type*} (Q : Matrix ι ι ℚ) : BoolMat ι :=
  ⟨fun a b => decide (Q a b = 1)⟩

private theorem matToBool_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℚ}
    (hA : ∀ a b, A a b = 0 ∨ A a b = 1) (hB : ∀ a b, B a b = 0 ∨ B a b = 1)
    (hAB : ∀ a b, (A * B) a b = 0 ∨ (A * B) a b = 1) :
    matToBool (A * B) = matToBool A * matToBool B := by
  apply boolMat_ext; intro a b
  rw [Bool.eq_iff_iff]
  change (matToBool (A * B)).val a b = true ↔
    (boolMatMul (matToBool A) (matToBool B)).val a b = true
  simp only [boolMatMul, matToBool, decide_eq_true_eq]
  rw [Matrix.mul_apply]
  constructor
  · intro hsum
    by_contra hno; push Not at hno
    have h0 : ∑ c : ι, A a c * B c b = 0 := Finset.sum_eq_zero fun c _ => by
      rcases hA a c with h1 | h1
      · simp [h1]
      · rcases hB c b with h2 | h2
        · simp [h2]
        · exact absurd h2 (hno c h1)
    linarith
  · rintro ⟨c, h1, h2⟩
    have hnn : ∀ x, 0 ≤ A a x * B x b := fun x =>
      mul_nonneg (by rcases hA a x with h | h <;> simp [h])
        (by rcases hB x b with h | h <;> simp [h])
    have hge : 1 ≤ ∑ x : ι, A a x * B x b := by
      calc (1 : ℚ) = A a c * B c b := by rw [h1, h2, mul_one]
        _ ≤ ∑ x, A a x * B x b := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ c)
    rcases hAB a b with h0 | h1'
    · rw [Matrix.mul_apply] at h0; linarith
    · rw [Matrix.mul_apply] at h1'; exact h1'

private theorem matToBool_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ}
    (hpow : ∀ t, 1 ≤ t → ∀ a b, (A ^ t) a b = 0 ∨ (A ^ t) a b = 1) :
    ∀ t, 1 ≤ t → matToBool (A ^ t) = matToBool A ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht' ih =>
    rw [pow_succ', pow_succ', ← ih]
    exact matToBool_mul (fun a b => by simpa using hpow 1 le_rfl a b)
      (hpow t ht') (fun a b => by rw [← pow_succ']; exact hpow (t + 1) (by omega) a b)

/-- The `{0, 1}`-permutation matrix of `π : Equiv.Perm R`: entry `(a, b)` is `1` iff `π a = b`. -/
private def permMat {R : Type*} [DecidableEq R] (π : Equiv.Perm R) : Matrix R R ℚ :=
  Matrix.of fun a b => if π a = b then 1 else 0

private theorem permMat_one {R : Type*} [DecidableEq R] :
    permMat (1 : Equiv.Perm R) = (1 : Matrix R R ℚ) := by
  ext a b; by_cases h : a = b <;> simp [permMat, Matrix.one_apply, h]

private theorem permMat_mul {R : Type*} [Fintype R] [DecidableEq R]
    (π₁ π₂ : Equiv.Perm R) :
    permMat π₁ * permMat π₂ = permMat (π₂ * π₁) := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single (π₁ a)]
  · by_cases h : π₂ (π₁ a) = c <;> simp [permMat, h]
  · intro b _ hb; simp [permMat, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMat_pow {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm R) (k : ℕ) :
    permMat π ^ k = permMat (π ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, permMat_one]
  | succ k ih => rw [pow_succ, ih, permMat_mul, pow_succ']

/-- Orbit equivalence relation for a subgroup `G ≤ Equiv.Perm R`. -/
private def orbitSetoid {R : Type*} (G : Subgroup (Equiv.Perm R)) : Setoid R where
  r a b := ∃ g : G, g.1 a = b
  iseqv :=
    ⟨fun a => ⟨1, rfl⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by simp [← hg]⟩,
     fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ => ⟨g₂ * g₁, by simp [h1, h2]⟩⟩

private abbrev OrbitIdx {R : Type*} (G : Subgroup (Equiv.Perm R)) :=
  Quotient (orbitSetoid G)

private abbrev OrbitElem {R : Type*} (G : Subgroup (Equiv.Perm R)) (O : OrbitIdx G) :=
  {r : R // Quotient.mk (orbitSetoid G) r = O}

private theorem orbit_card_pos {R : Type*} (G : Subgroup (Equiv.Perm R))
    (O : OrbitIdx G) [Fintype (OrbitElem G O)] :
    0 < Fintype.card (OrbitElem G O) := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep O
  exact Fintype.card_pos_iff.mpr ⟨⟨r, rfl⟩⟩

private theorem orbitElem_mem_action {R : Type*} (G : Subgroup (Equiv.Perm R))
    {O : OrbitIdx G} (g : G) (a : OrbitElem G O) :
    Quotient.mk (orbitSetoid G) (g.1 a.1) = O :=
  (Quotient.sound (s := orbitSetoid G) ⟨g⁻¹, by simp⟩).trans a.2

/-- For any `a, b` in the same `G`-orbit `O`, exactly `|G| / |O|` elements of `G` map `a` to `b`. -/
private theorem sum_group_indicator_orbit {R : Type*} [DecidableEq R]
    (G : Subgroup (Equiv.Perm R)) [Fintype G] (O : OrbitIdx G) [Fintype (OrbitElem G O)]
    (a b : OrbitElem G O) :
    (∑ g : G, (if g.1 a.1 = b.1 then (1 : ℚ) else 0)) * (Fintype.card (OrbitElem G O) : ℚ) =
      (Fintype.card G : ℚ) := by
  have hsame : ∀ x y : OrbitElem G O,
      ∑ g : G, (if g.1 x.1 = y.1 then (1 : ℚ) else 0) =
      ∑ g : G, (if g.1 x.1 = x.1 then (1 : ℚ) else 0) := by
    intro x y
    obtain ⟨h, hh⟩ := Quotient.exact (x.2.trans y.2.symm)
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
    have hiff : (h * g).1 x.1 = y.1 ↔ g.1 x.1 = x.1 := by
      change h.1 (g.1 x.1) = y.1 ↔ g.1 x.1 = x.1
      rw [← hh]; exact h.1.injective.eq_iff
    exact if_congr hiff.symm rfl rfl
  have htot : ∑ y : OrbitElem G O, ∑ g : G, (if g.1 a.1 = y.1 then (1 : ℚ) else 0) =
      (Fintype.card G : ℚ) := by
    rw [Finset.sum_comm]
    calc ∑ g : G, ∑ y : OrbitElem G O, (if g.1 a.1 = y.1 then (1 : ℚ) else 0)
        = ∑ _g : G, (1 : ℚ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single ⟨g.1 a.1, orbitElem_mem_action G g a⟩]
          · simp
          · intro y _ hy
            have hne : g.1 a.1 ≠ y.1 := fun h => hy (Subtype.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (Fintype.card G : ℚ) := by simp
  have hconst : ∑ y : OrbitElem G O, ∑ g : G, (if g.1 a.1 = y.1 then (1 : ℚ) else 0) =
      (Fintype.card (OrbitElem G O) : ℚ) *
        ∑ g : G, (if g.1 a.1 = b.1 then (1 : ℚ) else 0) := by
    calc ∑ y : OrbitElem G O, ∑ g : G, (if g.1 a.1 = y.1 then (1 : ℚ) else 0)
        = ∑ _y : OrbitElem G O, ∑ g : G, (if g.1 a.1 = b.1 then (1 : ℚ) else 0) :=
          Finset.sum_congr rfl fun y _ => (hsame a y).trans (hsame a b).symm
      _ = _ := by simp
  linarith

/-- Bernoulli-based inequality: if `f ^ (ℓ + 1) ≤ c ^ (ℓ + 2)` for all `ℓ`, then `f ≤ c`. -/
private theorem le_of_pow_le_pow_succ {f c : ℚ} (hc : 0 < c)
    (h : ∀ ℓ : ℕ, f ^ (ℓ + 1) ≤ c ^ (ℓ + 2)) : f ≤ c := by
  by_contra hlt
  push Not at hlt
  set δ : ℚ := (f - c) / c
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hc
  have hfc : f / c = 1 + δ := by simp only [δ]; field_simp; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (c / δ)
  have hbern : 1 + (n + 1 : ℕ) * δ ≤ (1 + δ) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) (n + 1)
  have hpow : (f / c) ^ (n + 1) ≤ c := by
    rw [div_pow, div_le_iff₀ (pow_pos hc _)]
    have h1 := h n
    have h2 : c ^ (n + 2) = c * c ^ (n + 1) := by rw [pow_succ']
    linarith
  rw [hfc] at hpow
  have hbig : c < 1 + ((n + 1 : ℕ) : ℚ) * δ := by
    have h1 : c < (n : ℚ) * δ := (div_lt_iff₀ hδ).mp hn
    push_cast; linarith
  linarith

/-- Permutation-matrix extraction from a minimal-rank idempotent sandwich `Q = E * Q * E`. -/
private theorem idempotent_sandwich_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E Q : Matrix ι ι ℚ} (hE01 : ∀ a b, E a b = 0 ∨ E a b = 1) (hEidem : E * E = E)
    (hQeq : Q = E * Q * E) (hQrank : Q.rank = E.rank)
    (hQpow01 : ∀ t : ℕ, 1 ≤ t → ∀ a b, (Q ^ t) a b = 0 ∨ (Q ^ t) a b = 1) :
    let R := {x : ι // E x x = 1}
    ∃ π : Equiv.Perm R, ∀ (t : ℕ), 1 ≤ t → ∀ a b : R,
      (Q ^ t) a.1 b.1 = (permMat (π ^ t)) a b := by
  intro R
  let A : Matrix ι R ℚ := Matrix.of fun i x => E i x.1
  let B : Matrix R ι ℚ := Matrix.of fun x j => E x.1 j
  have hfac := zero_one_idempotent_factorization hE01 hEidem
  let P : Matrix R R ℚ := B * Q * A
  have hEQ : E * Q = Q := by
    calc E * Q = E * (E * Q * E) := by rw [← hQeq]
      _ = (E * E) * Q * E := by simp only [Matrix.mul_assoc]
      _ = E * Q * E := by rw [hEidem]
      _ = Q := hQeq.symm
  have hQE : Q * E = Q := by
    calc Q * E = (E * Q * E) * E := by rw [← hQeq]
      _ = E * Q * (E * E) := by simp only [Matrix.mul_assoc]
      _ = E * Q * E := by rw [hEidem]
      _ = Q := hQeq.symm
  have hP_pow : ∀ t : ℕ, 1 ≤ t → ∀ a b : R, (P ^ t) a b = (Q ^ t) a.1 b.1 := by
    intro t ht a b
    have hpow : P ^ t = B * Q ^ t * A := by
      induction t, ht using Nat.le_induction with
      | base => simp [P]
      | succ t _ ih =>
        rw [pow_succ, ih, pow_succ]
        calc B * Q ^ t * A * (B * Q * A)
            = B * Q ^ t * (A * B) * Q * A := by simp only [Matrix.mul_assoc]
          _ = B * Q ^ t * (E * Q) * A := by rw [hfac.2.2]; simp only [Matrix.mul_assoc]
          _ = B * (Q ^ t * Q) * A := by rw [hEQ]; simp only [Matrix.mul_assoc]
    have hE_abs : E * Q ^ t * E = Q ^ t := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [pow_succ', ← Matrix.mul_assoc, hEQ, ← pow_succ', pow_succ, Matrix.mul_assoc, hQE]
    have hent : (B * Q ^ t * A) a b = (E * Q ^ t * E) a.1 b.1 := by
      simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Finset.sum_mul]
    rw [hpow, hent, hE_abs]
  have hP_rank : P.rank = Fintype.card R := by
    have hQfac : A * P * B = Q := by
      calc A * P * B = (A * B) * Q * (A * B) := by simp only [P, Matrix.mul_assoc]
        _ = E * Q * E := by rw [hfac.2.2]
        _ = Q := hQeq.symm
    have h1 : Q.rank ≤ P.rank := by
      rw [← hQfac]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h2 : P.rank ≤ Fintype.card R := matrix_rank_le_card P
    have h3 : E.rank = Fintype.card R := hfac.1
    omega
  obtain ⟨π, hπ⟩ := isPermMatrix_of_fullRank_zero_one_powers hP_rank
    (fun t ht a b => by rw [hP_pow t ht a b]; exact hQpow01 t ht a.1 b.1)
  have hP_eq : P = permMat π := by ext a b; exact hπ a b
  refine ⟨π, fun t ht a b => ?_⟩
  rw [← hP_pow t ht a b, hP_eq, permMat_pow]

/-! ### Standalone Orbit-Sum Upper Bound and Exact Composition Lemmas -/

private def orbitMat {R : Type*} {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G)
    (M : Matrix R R ℚ) : Matrix (OrbitElem G O) (OrbitElem G O) ℚ :=
  Matrix.of fun a b => M a.1 b.1

private def orbitGMat {R : Type*} [DecidableEq R] {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G)
    (g : G) : Matrix (OrbitElem G O) (OrbitElem G O) ℚ :=
  Matrix.of fun a b => if g.1 a.1 = b.1 then 1 else 0

private def orbitSumOf {R : Type*} {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G)
    [Fintype (OrbitElem G O)] (M : Matrix R R ℚ) : ℚ :=
  ∑ a : OrbitElem G O, ∑ b : OrbitElem G O, orbitMat O M a b

private theorem orbitMat_mul_g_mul_le {α R : Type*} [Fintype R] [DecidableEq R]
    {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G) [Fintype (OrbitElem G O)]
    (M : List α → Matrix R R ℚ) (eStar : List α)
    (h01 : ∀ w p q, M w p q = 0 ∨ M w p q = 1)
    (hmul : ∀ w₁ w₂, M w₁ * M w₂ = M (w₁ ++ eStar ++ w₂))
    (w₁ w₂ u : List α) (g : G) (hgu : M u = permMat g.1)
    (a b : OrbitElem G O) :
    (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b ≤
      orbitMat O (M (w₁ ++ eStar ++ u ++ eStar ++ w₂)) a b := by
  have hnn : ∀ w p q, 0 ≤ M w p q := fun w p q => by rcases h01 w p q with h | h <;> simp [h]
  have hMeq : M (w₁ ++ eStar ++ u ++ eStar ++ w₂) = M w₁ * M u * M w₂ := by rw [hmul, hmul]
  change (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b ≤
    M (w₁ ++ eStar ++ u ++ eStar ++ w₂) a.1 b.1
  rw [hMeq, hgu]
  simp only [Matrix.mul_apply, orbitMat, orbitGMat, permMat, Matrix.of_apply]
  have hstep1 : ∀ c : OrbitElem G O,
      (∑ x : OrbitElem G O, M w₁ a.1 x.1 * (if g.1 x.1 = c.1 then 1 else 0)) =
      M w₁ a.1 (g.1.symm c.1) := by
    intro c
    have hmem : Quotient.mk (orbitSetoid G) (g.1.symm c.1) = O :=
      (Quotient.sound (s := orbitSetoid G) ⟨g, by simp⟩).trans c.2
    rw [Finset.sum_eq_single ⟨g.1.symm c.1, hmem⟩]
    · simp
    · intro x _ hx
      have hne : g.1 x.1 ≠ c.1 := fun h =>
        hx (Subtype.ext (show x.1 = g.1.symm c.1 by rw [← h]; simp))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep2 : ∀ c : R,
      (∑ x : R, M w₁ a.1 x * (if g.1 x = c then 1 else 0)) = M w₁ a.1 (g.1.symm c) := by
    intro c
    rw [Finset.sum_eq_single (g.1.symm c)]
    · simp
    · intro x _ hx
      have hne : g.1 x ≠ c := fun h => hx (by rw [← h]; simp)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep1, hstep2]
  let f : OrbitElem G O → R := Subtype.val
  have himg : ∑ c ∈ Finset.univ.image f, M w₁ a.1 (g.1.symm c) * M w₂ c b.1 =
      ∑ c : OrbitElem G O, M w₁ a.1 (g.1.symm c.1) * M w₂ c.1 b.1 :=
    Finset.sum_image (f := fun c : R => M w₁ a.1 (g.1.symm c) * M w₂ c b.1)
      (fun _ _ _ _ h => Subtype.ext h)
  calc ∑ c : OrbitElem G O, M w₁ a.1 (g.1.symm c.1) * M w₂ c.1 b.1
      = ∑ c ∈ Finset.univ.image f, M w₁ a.1 (g.1.symm c) * M w₂ c b.1 := himg.symm
    _ ≤ ∑ c : R, M w₁ a.1 (g.1.symm c) * M w₂ c b.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
          mul_nonneg (hnn w₁ _ _) (hnn w₂ _ _)

/-- **Universal Orbit-Sum Bound**: `orbitSumOf O (M w) ≤ |O|` for every word `w`. -/
private theorem orbitSum_le_card_of_action {α R : Type*} [Fintype R] [DecidableEq R]
    {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G) [Fintype (OrbitElem G O)]
    (M : List α → Matrix R R ℚ) (eStar : List α)
    (h01 : ∀ w p q, M w p q = 0 ∨ M w p q = 1)
    (hmul : ∀ w₁ w₂, M w₁ * M w₂ = M (w₁ ++ eStar ++ w₂))
    (hreal : ∀ g : G, ∃ u : List α, M u = permMat g.1)
    (w : List α) :
    orbitSumOf O (M w) ≤ (Fintype.card (OrbitElem G O) : ℚ) := by
  classical
  have hnn : ∀ u (a b : OrbitElem G O), 0 ≤ orbitMat O (M u) a b := fun u a b => by
    rcases h01 u a.1 b.1 with h | h <;> simp [orbitMat, h]
  have hle1 : ∀ u (a b : OrbitElem G O), orbitMat O (M u) a b ≤ 1 := fun u a b => by
    rcases h01 u a.1 b.1 with h | h <;> simp [orbitMat, h]
  let c : ℚ := (Fintype.card (OrbitElem G O) : ℚ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (orbit_card_pos G O)
  let Gcard : ℚ := (Fintype.card G : ℚ)
  have hGcard_pos : 0 < Gcard := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(1 : G)⟩)
  let Avg : Matrix (OrbitElem G O) (OrbitElem G O) ℚ := Matrix.of fun _ _ => c⁻¹
  have hAvg_eq : Avg = Gcard⁻¹ • ∑ g : G, orbitGMat O g := by
    ext a b
    simp only [Avg, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, orbitGMat, smul_eq_mul]
    have hcnt := sum_group_indicator_orbit G O a b
    have hc0 : c ≠ 0 := ne_of_gt hc_pos
    have hG0 : Gcard ≠ 0 := ne_of_gt hGcard_pos
    change c⁻¹ = Gcard⁻¹ * ∑ g : G, if g.1 a.1 = b.1 then (1 : ℚ) else 0
    have hcnt' : (∑ g : G, if g.1 a.1 = b.1 then (1 : ℚ) else 0) * c = Gcard := hcnt
    field_simp [hc0, hG0]
    linarith
  have hpow_nn : ∀ (ℓ : ℕ) (a b : OrbitElem G O),
      0 ≤ ((Avg * orbitMat O (M w)) ^ ℓ) a b := by
    intro ℓ
    induction ℓ with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ ℓ ih =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (ih x b)
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)) (hnn w z x)
  have hentry_le : ∀ (ℓ : ℕ) (y : List α) (a b : OrbitElem G O),
      (orbitMat O (M y) * (Avg * orbitMat O (M w)) ^ ℓ) a b ≤ 1 := by
    intro ℓ
    induction ℓ with
    | zero => intro y a b; rw [pow_zero, Matrix.mul_one]; exact hle1 y a b
    | succ ℓ ih =>
      intro y a b
      have hstep : orbitMat O (M y) * (Avg * orbitMat O (M w)) ^ (ℓ + 1) =
          Gcard⁻¹ • ∑ g : G,
            (orbitMat O (M y) * orbitGMat O g * orbitMat O (M w)) *
              (Avg * orbitMat O (M w)) ^ ℓ := by
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAvg_eq, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hstep, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hsum_le : ∑ g : G,
          ((orbitMat O (M y) * orbitGMat O g * orbitMat O (M w)) *
            (Avg * orbitMat O (M w)) ^ ℓ) a b ≤ ∑ _g : G, (1 : ℚ) := by
        refine Finset.sum_le_sum fun g _ => ?_
        obtain ⟨u, hgu⟩ := hreal g
        have hmul_le : ((orbitMat O (M y) * orbitGMat O g * orbitMat O (M w)) *
            (Avg * orbitMat O (M w)) ^ ℓ) a b ≤
            (orbitMat O (M (y ++ eStar ++ u ++ eStar ++ w)) *
              (Avg * orbitMat O (M w)) ^ ℓ) a b := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
            (orbitMat_mul_g_mul_le O M eStar h01 hmul y w u g hgu a x) (hpow_nn ℓ x b)
        exact hmul_le.trans (ih (y ++ eStar ++ u ++ eStar ++ w) a b)
      calc Gcard⁻¹ * ∑ g : G, ((orbitMat O (M y) * orbitGMat O g * orbitMat O (M w)) *
              (Avg * orbitMat O (M w)) ^ ℓ) a b
          ≤ Gcard⁻¹ * ∑ _g : G, (1 : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hGcard_pos))
        _ = 1 := by simp [Gcard, ne_of_gt hGcard_pos]
  have hsum_pow : ∀ ℓ : ℕ,
      ∑ a : OrbitElem G O, ∑ b : OrbitElem G O,
        (orbitMat O (M w) * (Avg * orbitMat O (M w)) ^ ℓ) a b =
      (orbitSumOf O (M w)) ^ (ℓ + 1) / c ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [orbitSumOf]
    | succ ℓ ih =>
      have hmat : orbitMat O (M w) * (Avg * orbitMat O (M w)) ^ (ℓ + 1) =
          (orbitMat O (M w) * (Avg * orbitMat O (M w)) ^ ℓ) * Avg * orbitMat O (M w) := by
        rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [hmat]
      set X := orbitMat O (M w) * (Avg * orbitMat O (M w)) ^ ℓ
      have hfactor : ∑ a : OrbitElem G O, ∑ b : OrbitElem G O,
          (X * Avg * orbitMat O (M w)) a b =
          c⁻¹ * (∑ a, ∑ x, X a x) * orbitSumOf O (M w) := by
        have hstep1 : ∀ a b, (X * Avg * orbitMat O (M w)) a b =
            (c⁻¹ * ∑ x, X a x) * ∑ z, orbitMat O (M w) z b := fun a b => by
          simp only [Matrix.mul_apply, Avg, Matrix.of_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_mul, mul_comm _ c⁻¹]
        simp_rw [hstep1]
        rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      rw [hfactor, ih]
      have hc0 : c ≠ 0 := ne_of_gt hc_pos
      field_simp [hc0]
      ring
  apply le_of_pow_le_pow_succ hc_pos
  intro ℓ
  have h1 : (orbitSumOf O (M w)) ^ (ℓ + 1) / c ^ ℓ ≤ c ^ 2 := by
    rw [← hsum_pow ℓ]
    calc ∑ a, ∑ b, (orbitMat O (M w) * (Avg * orbitMat O (M w)) ^ ℓ) a b
        ≤ ∑ _a : OrbitElem G O, ∑ _b : OrbitElem G O, (1 : ℚ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry_le ℓ w a b
      _ = c ^ 2 := by simp [c, sq]
  rw [div_le_iff₀ (pow_pos hc_pos ℓ)] at h1
  have hpow : c ^ 2 * c ^ ℓ = c ^ (ℓ + 2) := by rw [← pow_add]; congr 1; omega
  linarith

/-- **Exact Composition Lemma**: if `orbitSumOf O (M w₁) = |O|` and `orbitSumOf O (M w₂) = |O|`,
then `orbitMat O (M (w₁ ++ eStar ++ w₂)) = orbitMat O (M w₁) * orbitMat O (M w₂)` and its sum is
still `|O|`. -/
private theorem exact_comp_of_orbitSum_eq {α R : Type*} [Fintype R] [DecidableEq R]
    {G : Subgroup (Equiv.Perm R)} (O : OrbitIdx G) [Fintype (OrbitElem G O)]
    (M : List α → Matrix R R ℚ) (eStar : List α)
    (h01 : ∀ w p q, M w p q = 0 ∨ M w p q = 1)
    (hmul : ∀ w₁ w₂, M w₁ * M w₂ = M (w₁ ++ eStar ++ w₂))
    (heStar : M eStar = 1)
    (hreal : ∀ g : G, ∃ u : List α, M u = permMat g.1)
    (w₁ w₂ : List α)
    (hw₁ : orbitSumOf O (M w₁) = (Fintype.card (OrbitElem G O) : ℚ))
    (hw₂ : orbitSumOf O (M w₂) = (Fintype.card (OrbitElem G O) : ℚ)) :
    orbitMat O (M (w₁ ++ eStar ++ w₂)) = orbitMat O (M w₁) * orbitMat O (M w₂) ∧
      orbitSumOf O (M (w₁ ++ eStar ++ w₂)) = (Fintype.card (OrbitElem G O) : ℚ) := by
  classical
  let c : ℚ := (Fintype.card (OrbitElem G O) : ℚ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (orbit_card_pos G O)
  let Gcard : ℚ := (Fintype.card G : ℚ)
  let S (g : G) : ℚ :=
    ∑ a : OrbitElem G O, ∑ b : OrbitElem G O,
      (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b
  have hS_le : ∀ g : G, S g ≤ c := by
    intro g
    obtain ⟨u, hgu⟩ := hreal g
    calc S g ≤ orbitSumOf O (M (w₁ ++ eStar ++ u ++ eStar ++ w₂)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            orbitMat_mul_g_mul_le O M eStar h01 hmul w₁ w₂ u g hgu a b
      _ ≤ c := orbitSum_le_card_of_action O M eStar h01 hmul hreal _
  have hS_sum : ∑ g : G, S g = Gcard * c := by
    have hcnt : ∀ x z : OrbitElem G O, ∑ g : G, orbitGMat O g x z = Gcard / c := fun x z =>
      (eq_div_iff (ne_of_gt hc_pos)).mpr (sum_group_indicator_orbit G O x z)
    have hinner : ∀ a b : OrbitElem G O,
        ∑ g : G, (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b =
        ((Gcard / c) * ∑ x, orbitMat O (M w₁) a x) * ∑ z, orbitMat O (M w₂) z b := by
      intro a b
      have h1 : ∀ g : G, (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b =
          ∑ z, ∑ x, orbitMat O (M w₁) a x * orbitGMat O g x z * orbitMat O (M w₂) z b := fun g => by
        simp only [Matrix.mul_apply, Finset.sum_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ z, ∑ g : G, ∑ x, orbitMat O (M w₁) a x * orbitGMat O g x z * orbitMat O (M w₂) z b
          = ∑ z, ∑ x, ∑ g : G,
              orbitMat O (M w₁) a x * orbitGMat O g x z * orbitMat O (M w₂) z b :=
            Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = ∑ z, ∑ x, orbitMat O (M w₁) a x * (Gcard / c) * orbitMat O (M w₂) z b := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hcnt x z]
        _ = ((Gcard / c) * ∑ x, orbitMat O (M w₁) a x) * ∑ z, orbitMat O (M w₂) z b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
    calc ∑ g : G, S g
        = ∑ a, ∑ b, ∑ g : G, (orbitMat O (M w₁) * orbitGMat O g * orbitMat O (M w₂)) a b := by
          simp only [S]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ((Gcard / c) * ∑ x, orbitMat O (M w₁) a x) * ∑ z, orbitMat O (M w₂) z b := by
          simp_rw [hinner]
      _ = (Gcard / c) * orbitSumOf O (M w₁) * orbitSumOf O (M w₂) := by
          rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ = Gcard * c := by
          rw [hw₁, hw₂]; change Gcard / c * c * c = Gcard * c; field_simp [ne_of_gt hc_pos]
  have hS_eq : ∀ g : G, S g = c := by
    intro g
    by_contra hne
    have hsum_lt : ∑ g' : G, S g' < ∑ _g' : G, c :=
      Finset.sum_lt_sum (fun g' _ => hS_le g') ⟨g, Finset.mem_univ g, lt_of_le_of_ne (hS_le g) hne⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    linarith
  have hg1 : orbitGMat O (1 : G) = 1 := by
    ext a b
    by_cases h : a = b
    · subst h; simp [orbitGMat]
    · have hne : a.1 ≠ b.1 := fun heq => h (Subtype.ext heq)
      simp [orbitGMat, h, hne]
  have he1 : M (w₁ ++ eStar ++ eStar ++ eStar ++ w₂) = M (w₁ ++ eStar ++ w₂) := by
    rw [← hmul, ← hmul, heStar, Matrix.mul_one, hmul]
  have hle_pt : ∀ a b : OrbitElem G O,
      (orbitMat O (M w₁) * orbitMat O (M w₂)) a b ≤ orbitMat O (M (w₁ ++ eStar ++ w₂)) a b := by
    intro a b
    have h := orbitMat_mul_g_mul_le O M eStar h01 hmul w₁ w₂ eStar 1
      (by rw [heStar, Subgroup.coe_one, permMat_one]) a b
    rw [hg1, Matrix.mul_one, he1] at h
    exact h
  have hsum_lhs : ∑ a, ∑ b, (orbitMat O (M w₁) * orbitMat O (M w₂)) a b = c := by
    simpa [S, hg1] using hS_eq 1
  have hsum_rhs : orbitSumOf O (M (w₁ ++ eStar ++ w₂)) = c :=
    le_antisymm (orbitSum_le_card_of_action O M eStar h01 hmul hreal _) (by
      rw [← hsum_lhs]; exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle_pt a b)
  refine ⟨?_, hsum_rhs⟩
  ext a b
  by_contra hne
  have hsum_lt : ∑ a', ∑ b', (orbitMat O (M w₁) * orbitMat O (M w₂)) a' b' <
      orbitSumOf O (M (w₁ ++ eStar ++ w₂)) :=
    Finset.sum_lt_sum (fun a' _ => Finset.sum_le_sum fun b' _ => hle_pt a' b')
      ⟨a, Finset.mem_univ a, Finset.sum_lt_sum (fun b' _ => hle_pt a b')
        ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hle_pt a b) (Ne.symm hne)⟩⟩
  linarith

end PermOrbits

/-! ## 3. Bad-Block Words and Main Orbit-Decomposition Theorem -/

section BadBlockOrbits

private def IsBadWord (m k : ℕ) (u : List (Fin 4)) : Prop :=
  ∃ Ws : List (Block m k), Ws ≠ [] ∧ (∀ W ∈ Ws, IsBadBlock W) ∧ u = encBlocks Ws

private theorem exists_badBlock (m k : ℕ) (hk : 0 < k) : ∃ W : Block m k, IsBadBlock W :=
  ⟨fun _ => (∅, ∅), isBadBlock_iff.mpr ⟨⟨0, hk⟩, Finset.disjoint_empty_left ∅⟩⟩

private theorem isBadWord_single {m k : ℕ} {W : Block m k} (hbad : IsBadBlock W) :
    IsBadWord m k (encBlock W) :=
  ⟨[W], List.cons_ne_nil _ _, by simp [hbad], by simp [encBlocks_cons, encBlocks_nil]⟩

private theorem isBadWord_append {m k : ℕ} {u v : List (Fin 4)}
    (hu : IsBadWord m k u) (hv : IsBadWord m k v) : IsBadWord m k (u ++ v) := by
  obtain ⟨Ws₁, hne₁, hbad₁, rfl⟩ := hu
  obtain ⟨Ws₂, _, hbad₂, rfl⟩ := hv
  refine ⟨Ws₁ ++ Ws₂, List.append_ne_nil_of_left_ne_nil hne₁ Ws₂, ?_, (encBlocks_append _ _).symm⟩
  intro W hW
  rcases List.mem_append.mp hW with h | h
  · exact hbad₁ W h
  · exact hbad₂ W h

private theorem isBadWord_repeatWord {m k : ℕ} {u : List (Fin 4)} (hu : IsBadWord m k u)
    {t : ℕ} (ht : 1 ≤ t) : IsBadWord m k (repeatWord t u) := by
  induction t, ht using Nat.le_induction with
  | base => simpa [repeatWord_one] using hu
  | succ t _ ih => rw [repeatWord_succ]; exact isBadWord_append hu ih

private theorem not_mem_hsLanguage_of_isBadWord {m k : ℕ} {u : List (Fin 4)}
    (hu : IsBadWord m k u) : u ∉ hsLanguage m k := by
  intro hmem
  obtain ⟨Ws₁, _, hbad₁, rfl⟩ := hu
  obtain ⟨Ws₂, ⟨W, hWmem, hgood⟩, heq⟩ := mem_hsLanguage_iff.mp hmem
  have hWs : Ws₁ = Ws₂ := encBlocks_injective heq
  subst hWs
  exact (isBadBlock_iff_not_isGoodBlock.mp (hbad₁ W hWmem)) hgood

private theorem mem_hsLanguage_of_good_middle {m k : ℕ} {u v : List (Fin 4)} {W : Block m k}
    (hu : IsBadWord m k u) (hv : IsBadWord m k v) (hgood : IsGoodBlock W) :
    u ++ encBlock W ++ v ∈ hsLanguage m k := by
  obtain ⟨Ws₁, _, _, rfl⟩ := hu
  obtain ⟨Ws₂, _, _, rfl⟩ := hv
  rw [mem_hsLanguage_iff]
  refine ⟨Ws₁ ++ [W] ++ Ws₂, ⟨W, by simp, hgood⟩, ?_⟩
  simp [encBlocks_append, encBlocks_cons]

/-- Given two disjoint state subsets `S₁, S₂` on which `z ++ eStar` acts as permutations `π₁, π₂`
and a connecting path `x₁ →^{eStar ++ z ++ eStar} y₂`, construct an IDA witness contradicting
`IsFNFA M`. -/
private theorem ida_from_two_perms {σ S₁ S₂ : Type*} [Fintype σ] [DecidableEq σ]
    [Finite S₁] [DecidableEq S₁] [Finite S₂] [DecidableEq S₂]
    (M : NFA (Fin 4) σ) (htrim : IsTrimmed M) (hMFNFA : IsFNFA M)
    (eStar z : List (Fin 4)) (heStar_idem : reachMat M eStar * reachMat M eStar = reachMat M eStar)
    (f₁ : S₁ → σ) (f₂ : S₂ → σ) (π₁ : Equiv.Perm S₁) (π₂ : Equiv.Perm S₂)
    (hpath₁ : ∀ t, 1 ≤ t → ∀ a b : S₁, (permMat (π₁ ^ t)) a b = 1 →
      Nonempty (M.Path (f₁ a) (f₁ b) (eStar ++ repeatWord t (z ++ eStar) ++ eStar)))
    (hpath₂ : ∀ t, 1 ≤ t → ∀ a b : S₂, (permMat (π₂ ^ t)) a b = 1 →
      Nonempty (M.Path (f₂ a) (f₂ b) (eStar ++ repeatWord t (z ++ eStar) ++ eStar)))
    (x₁ : S₁) (y₂ : S₂)
    (hx₁_z_y₂ : Nonempty (M.Path (f₁ x₁) (f₂ y₂) (eStar ++ z ++ eStar)))
    (hdisj : ∀ (a : S₁) (b : S₂), f₁ a ≠ f₂ b) : False := by
  have := Fintype.ofFinite S₁
  have := Fintype.ofFinite S₂
  let L₁ := Fintype.card (Equiv.Perm S₁)
  let L₂ := Fintype.card (Equiv.Perm S₂)
  let L := L₁ * L₂
  have hLpos : 1 ≤ L :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨1⟩) (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hπ₁L : π₁ ^ L = 1 := by
    rw [show L = L₁ * L₂ from rfl, pow_mul, pow_card_eq_one, one_pow]
  have hπ₂L : π₂ ^ L = 1 := by
    rw [show L = L₁ * L₂ from rfl, mul_comm, pow_mul, pow_card_eq_one, one_pow]
  let b : S₂ := (π₂ ^ (L - 1)) y₂
  let X : List (Fin 4) := eStar ++ repeatWord L (z ++ eStar)
  have hcollapse_trail : ∀ {t : ℕ} (ht : 1 ≤ t) {p q : σ},
      Nonempty (M.Path p q (eStar ++ repeatWord t (z ++ eStar) ++ eStar)) →
      Nonempty (M.Path p q (eStar ++ repeatWord t (z ++ eStar))) := by
    intro t ht p q hp
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [← reachMat_apply_eq_true] at hp ⊢
    simp only [repeatWord_succ', reachMat_append, mul_assoc] at hp ⊢
    rwa [heStar_idem] at hp
  have hxx : Nonempty (M.Path (f₁ x₁) (f₁ x₁) X) :=
    hcollapse_trail hLpos (hpath₁ L hLpos x₁ x₁ (by rw [hπ₁L, permMat_one, Matrix.one_apply_eq]))
  have hbb : Nonempty (M.Path (f₂ b) (f₂ b) X) :=
    hcollapse_trail hLpos (hpath₂ L hLpos b b (by rw [hπ₂L, permMat_one, Matrix.one_apply_eq]))
  have hxb : Nonempty (M.Path (f₁ x₁) (f₂ b) X) := by
    by_cases hL1 : L = 1
    · have hb_eq : b = y₂ := by simp [b, hL1]
      rw [hb_eq]; simpa [X, hL1, repeatWord_one, List.append_assoc] using hx₁_z_y₂
    · have hLm1 : 1 ≤ L - 1 := by omega
      have hyb : Nonempty (M.Path (f₂ y₂) (f₂ b) (eStar ++ repeatWord (L - 1) (z ++ eStar))) :=
        hcollapse_trail hLm1 (hpath₂ (L - 1) hLm1 y₂ b (by simp [permMat, b]))
      obtain ⟨P1⟩ := hx₁_z_y₂; obtain ⟨P2⟩ := hyb
      have hraw : Nonempty (M.Path (f₁ x₁) (f₂ b)
          ((eStar ++ z ++ eStar) ++ (eStar ++ repeatWord (L - 1) (z ++ eStar)))) :=
        ⟨pathAppend P1 P2⟩
      have hXeq : X = (eStar ++ z) ++ eStar ++ repeatWord (L - 1) (z ++ eStar) := by
        have hLsplit : L = (L - 1) + 1 := by omega
        calc X = eStar ++ repeatWord ((L - 1) + 1) (z ++ eStar) := by simp only [X, ← hLsplit]
          _ = (eStar ++ z) ++ eStar ++ repeatWord (L - 1) (z ++ eStar) := by
              rw [repeatWord_succ]; simp only [List.append_assoc]
      rw [hXeq, ← reachMat_apply_eq_true]
      rw [← reachMat_apply_eq_true] at hraw
      simp only [reachMat_append, mul_assoc] at hraw ⊢
      rwa [← mul_assoc (reachMat M eStar) (reachMat M eStar), heStar_idem] at hraw
  exact not_ida_of_isFNFA htrim hMFNFA (hdisj x₁ b)
    ((pathCount_pos_iff_nonempty M _ _ X).mpr hxx)
    ((pathCount_pos_iff_nonempty M _ _ X).mpr hxb)
    ((pathCount_pos_iff_nonempty M _ _ X).mpr hbb)

private theorem mat_idem_of_bool_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {eStar w_min : List (Fin 4)} {tW : ℕ} (htW : 1 ≤ tW)
    (Q : List (Fin 4) → Matrix ι ι ℚ)
    (h01 : ∀ w a b, Q w a b = 0 ∨ Q w a b = 1)
    (hrep : ∀ t, 1 ≤ t → Q (repeatWord t (w_min ++ eStar)) = Q w_min ^ t)
    (hmul : Q (repeatWord tW (w_min ++ eStar) ++ eStar ++ repeatWord tW (w_min ++ eStar)) =
      Q (repeatWord tW (w_min ++ eStar)) * Q (repeatWord tW (w_min ++ eStar)))
    (hid : matToBool (Q w_min) ^ tW * matToBool (Q w_min) ^ tW = matToBool (Q w_min) ^ tW) :
    let eW := repeatWord tW (w_min ++ eStar)
    Q eW * Q eW = Q eW := by
  intro eW
  have hpow01 : ∀ t, 1 ≤ t → ∀ a b, (Q w_min ^ t) a b = 0 ∨ (Q w_min ^ t) a b = 1 :=
    fun t ht a b => by rw [← hrep t ht]; exact h01 _ a b
  have hmul01 : ∀ a b, (Q eW * Q eW) a b = 0 ∨ (Q eW * Q eW) a b = 1 := fun a b => by
    rw [← hmul]; exact h01 _ a b
  have hb : matToBool (Q eW * Q eW) = matToBool (Q eW) := by
    rw [matToBool_mul (h01 eW) (h01 eW) hmul01, hrep tW htW, matToBool_pow hpow01 tW htW]
    exact hid
  ext a b
  have heqb := congrFun (congrFun (congrArg BoolMat.val hb) a) b
  simp only [matToBool, decide_eq_decide] at heqb
  rcases hmul01 a b with h1 | h1 <;> rcases h01 eW a b with h2 | h2 <;> simp_all

private theorem exists_diag_one_of_idem {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℚ} (hE01 : ∀ a b, E a b = 0 ∨ E a b = 1) (hEidem : E * E = E)
    (hsum_pos : (0 : ℚ) < ∑ a, ∑ b, E a b) : ∃ x : ι, E x x = 1 := by
  classical
  have hne : E ≠ 0 := by intro h0; simp [h0] at hsum_pos
  have htr : E.trace ≠ 0 := fun ht0 => hne (eq_zero_of_idempotent_trace_zero hEidem ht0)
  by_contra hno; push Not at hno
  exact htr (Finset.sum_eq_zero fun x _ => (hE01 x x).resolve_right (hno x))

/-- Existence of a minimal-rank simultaneous idempotent word in the full-sum subsemigroup `SW`. -/
private theorem exists_minimal_idem_SW {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (eStar w₀ : List (Fin 4))
    (Q₁ : List (Fin 4) → Matrix ι₁ ι₁ ℚ) (Q₂ : List (Fin 4) → Matrix ι₂ ι₂ ℚ)
    (SW : List (Fin 4) → Prop) (hSW_w₀ : SW w₀)
    (hQ1_01 : ∀ w a b, Q₁ w a b = 0 ∨ Q₁ w a b = 1)
    (hQ2_01 : ∀ w a b, Q₂ w a b = 0 ∨ Q₂ w a b = 1)
    (hSW_mul : ∀ w₁ w₂, SW w₁ → SW w₂ →
      SW (w₁ ++ eStar ++ w₂) ∧ Q₁ (w₁ ++ eStar ++ w₂) = Q₁ w₁ * Q₁ w₂ ∧
        Q₂ (w₁ ++ eStar ++ w₂) = Q₂ w₁ * Q₂ w₂)
    (hSW_rep : ∀ (w : List (Fin 4)) (t : ℕ), 1 ≤ t → SW w →
      SW (repeatWord t (w ++ eStar)) ∧ Q₁ (repeatWord t (w ++ eStar)) = Q₁ w ^ t ∧
        Q₂ (repeatWord t (w ++ eStar)) = Q₂ w ^ t) :
    ∃ eW : List (Fin 4), SW eW ∧
      Q₁ eW * Q₁ eW = Q₁ eW ∧ Q₂ eW * Q₂ eW = Q₂ eW ∧
      ∀ w, SW w → (Q₁ eW).rank + (Q₂ eW).rank ≤ (Q₁ w).rank + (Q₂ w).rank := by
  classical
  have hSW_ex : ∃ n : ℕ, ∃ w : List (Fin 4), SW w ∧ (Q₁ w).rank + (Q₂ w).rank = n :=
    ⟨_, w₀, hSW_w₀, rfl⟩
  let rSW := Nat.find hSW_ex
  obtain ⟨w_min, hw_min_SW, hw_min_rank⟩ := Nat.find_spec hSW_ex
  have hrSW_le : ∀ w, SW w → rSW ≤ (Q₁ w).rank + (Q₂ w).rank := fun w hw =>
    Nat.find_min' hSW_ex ⟨w, hw, rfl⟩
  obtain ⟨tW, htW_pos, htW_idem⟩ :=
    exists_idempotent_pow (matToBool (Q₁ w_min), matToBool (Q₂ w_min))
  let eW : List (Fin 4) := repeatWord tW (w_min ++ eStar)
  obtain ⟨heW_SW, heW_Q1, heW_Q2⟩ := hSW_rep w_min tW htW_pos hw_min_SW
  have hE1_idem : Q₁ eW * Q₁ eW = Q₁ eW :=
    mat_idem_of_bool_idem htW_pos Q₁ hQ1_01 (fun t ht => (hSW_rep w_min t ht hw_min_SW).2.1)
      (hSW_mul eW eW heW_SW heW_SW).2.1 (congrArg Prod.fst htW_idem)
  have hE2_idem : Q₂ eW * Q₂ eW = Q₂ eW :=
    mat_idem_of_bool_idem htW_pos Q₂ hQ2_01 (fun t ht => (hSW_rep w_min t ht hw_min_SW).2.2)
      (hSW_mul eW eW heW_SW heW_SW).2.2 (congrArg Prod.snd htW_idem)
  have heW_rank : (Q₁ eW).rank + (Q₂ eW).rank = rSW := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' htW_pos
    have hr1 : (Q₁ eW).rank ≤ (Q₁ w_min).rank := by
      rw [heW_Q1, pow_succ']; exact Matrix.rank_mul_le_left _ _
    have hr2 : (Q₂ eW).rank ≤ (Q₂ w_min).rank := by
      rw [heW_Q2, pow_succ']; exact Matrix.rank_mul_le_left _ _
    have hge := hrSW_le eW heW_SW; omega
  exact ⟨eW, heW_SW, hE1_idem, hE2_idem, fun w hw => heW_rank ▸ hrSW_le w hw⟩

/-- Standalone IDA contradiction: if a word `w₀` admits a path `r₁ →^{eStar ++ w₀ ++ eStar} r₂`
between two disjoint orbits `O₁, O₂` and achieves full orbit sum on BOTH `O₁` and `O₂`, then `M`
contains an IDA configuration, contradicting `IsFNFA M`. -/
private theorem not_full_both_orbits_ida {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin 4) σ) (htrim : IsTrimmed M) (hMFNFA : IsFNFA M)
    (eStar w₀ : List (Fin 4)) (heStar_idem : reachMat M eStar * reachMat M eStar = reachMat M eStar)
    {R₁ R₂ : Type*} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    (emb₁ : R₁ → σ) (emb₂ : R₂ → σ)
    (M₁ : List (Fin 4) → Matrix R₁ R₁ ℚ) (M₂ : List (Fin 4) → Matrix R₂ R₂ ℚ)
    (h1_01 : ∀ w a b, M₁ w a b = 0 ∨ M₁ w a b = 1)
    (h2_01 : ∀ w a b, M₂ w a b = 0 ∨ M₂ w a b = 1)
    (h1_mul : ∀ w₁ w₂, M₁ w₁ * M₁ w₂ = M₁ (w₁ ++ eStar ++ w₂))
    (h2_mul : ∀ w₁ w₂, M₂ w₁ * M₂ w₂ = M₂ (w₁ ++ eStar ++ w₂))
    (h1_eStar : M₁ eStar = 1) (h2_eStar : M₂ eStar = 1)
    (h1_pad : ∀ w, M₁ (w ++ eStar) = M₁ w) (h2_pad : ∀ w, M₂ (w ++ eStar) = M₂ w)
    (h1_path : ∀ w a b, M₁ w a b = 1 → Nonempty (M.Path (emb₁ a) (emb₁ b) (eStar ++ w ++ eStar)))
    (h2_path : ∀ w a b, M₂ w a b = 1 → Nonempty (M.Path (emb₂ a) (emb₂ b) (eStar ++ w ++ eStar)))
    (G₁ : Subgroup (Equiv.Perm R₁))
    (G₂ : Subgroup (Equiv.Perm R₂))
    (O₁ : OrbitIdx G₁) [Fintype (OrbitElem G₁ O₁)]
    (O₂ : OrbitIdx G₂) [Fintype (OrbitElem G₂ O₂)]
    (hreal₁ : ∀ g : G₁, ∃ u, M₁ u = permMat g.1 ∧
      orbitSumOf O₁ (M₁ u) = (Fintype.card (OrbitElem G₁ O₁) : ℚ) ∧
      orbitSumOf O₂ (M₂ u) = (Fintype.card (OrbitElem G₂ O₂) : ℚ))
    (hreal₂ : ∀ g : G₂, ∃ u, M₂ u = permMat g.1 ∧
      orbitSumOf O₁ (M₁ u) = (Fintype.card (OrbitElem G₁ O₁) : ℚ) ∧
      orbitSumOf O₂ (M₂ u) = (Fintype.card (OrbitElem G₂ O₂) : ℚ))
    (r₁ : OrbitElem G₁ O₁) (r₂ : OrbitElem G₂ O₂)
    (hr₁r₂ : Nonempty (M.Path (emb₁ r₁.1) (emb₂ r₂.1) (eStar ++ w₀ ++ eStar)))
    (hdisj : ∀ (x : OrbitElem G₁ O₁) (y : OrbitElem G₂ O₂), emb₁ x.1 ≠ emb₂ y.1)
    (hfull₁ : orbitSumOf O₁ (M₁ w₀) = (Fintype.card (OrbitElem G₁ O₁) : ℚ))
    (hfull₂ : orbitSumOf O₂ (M₂ w₀) = (Fintype.card (OrbitElem G₂ O₂) : ℚ)) :
    False := by
  let Q₁ (w : List (Fin 4)) := orbitMat O₁ (M₁ w)
  let Q₂ (w : List (Fin 4)) := orbitMat O₂ (M₂ w)
  have hQ1_01 : ∀ w a b, Q₁ w a b = 0 ∨ Q₁ w a b = 1 := fun w a b => h1_01 w a.1 b.1
  have hQ2_01 : ∀ w a b, Q₂ w a b = 0 ∨ Q₂ w a b = 1 := fun w a b => h2_01 w a.1 b.1
  let SW (w : List (Fin 4)) : Prop :=
    orbitSumOf O₁ (M₁ w) = (Fintype.card (OrbitElem G₁ O₁) : ℚ) ∧
    orbitSumOf O₂ (M₂ w) = (Fintype.card (OrbitElem G₂ O₂) : ℚ)
  have hSW_w₀ : SW w₀ := ⟨hfull₁, hfull₂⟩
  have hSW_mul : ∀ w₁ w₂, SW w₁ → SW w₂ →
      SW (w₁ ++ eStar ++ w₂) ∧ Q₁ (w₁ ++ eStar ++ w₂) = Q₁ w₁ * Q₁ w₂ ∧
        Q₂ (w₁ ++ eStar ++ w₂) = Q₂ w₁ * Q₂ w₂ := by
    intro w₁ w₂ h1 h2
    obtain ⟨hq1, hs1⟩ := exact_comp_of_orbitSum_eq O₁ M₁ eStar h1_01 h1_mul h1_eStar
      (fun g => by obtain ⟨u, hu, _⟩ := hreal₁ g; exact ⟨u, hu⟩) w₁ w₂ h1.1 h2.1
    obtain ⟨hq2, hs2⟩ := exact_comp_of_orbitSum_eq O₂ M₂ eStar h2_01 h2_mul h2_eStar
      (fun g => by obtain ⟨u, hu, _⟩ := hreal₂ g; exact ⟨u, hu⟩) w₁ w₂ h1.2 h2.2
    exact ⟨⟨hs1, hs2⟩, hq1, hq2⟩
  have hSW_rep : ∀ (w : List (Fin 4)) (t : ℕ), 1 ≤ t → SW w →
      SW (repeatWord t (w ++ eStar)) ∧ Q₁ (repeatWord t (w ++ eStar)) = Q₁ w ^ t ∧
        Q₂ (repeatWord t (w ++ eStar)) = Q₂ w ^ t := by
    intro w t ht hw
    induction t, ht using Nat.le_induction with
    | base =>
      have h1 : Q₁ (w ++ eStar) = Q₁ w := by ext a b; simp [Q₁, orbitMat, h1_pad]
      have h2 : Q₂ (w ++ eStar) = Q₂ w := by ext a b; simp [Q₂, orbitMat, h2_pad]
      refine ⟨⟨?_, ?_⟩, by simpa [repeatWord_one, pow_one] using h1,
        by simpa [repeatWord_one, pow_one] using h2⟩
      · rw [repeatWord_one, orbitSumOf, show orbitMat O₁ (M₁ (w ++ eStar)) = Q₁ w from h1]
        exact hw.1
      · rw [repeatWord_one, orbitSumOf, show orbitMat O₂ (M₂ (w ++ eStar)) = Q₂ w from h2]
        exact hw.2
    | succ t _ ih =>
      obtain ⟨hsw, hq1, hq2⟩ := ih
      obtain ⟨hsw', hq1', hq2'⟩ := hSW_mul w (repeatWord t (w ++ eStar)) hw hsw
      rw [repeatWord_succ]
      exact ⟨hsw', by rw [hq1', hq1, pow_succ'], by rw [hq2', hq2, pow_succ']⟩
  obtain ⟨eW, heW_SW, hE1_idem, hE2_idem, hrSW_le⟩ :=
    exists_minimal_idem_SW eStar w₀ Q₁ Q₂ SW hSW_w₀ hQ1_01 hQ2_01 hSW_mul hSW_rep
  have hpos1 : (0 : ℚ) < ∑ a, ∑ b, Q₁ eW a b := by
    rw [show ∑ a, ∑ b, Q₁ eW a b = orbitSumOf O₁ (M₁ eW) from rfl, heW_SW.1]
    exact Nat.cast_pos.mpr (orbit_card_pos G₁ O₁)
  have hpos2 : (0 : ℚ) < ∑ a, ∑ b, Q₂ eW a b := by
    rw [show ∑ a, ∑ b, Q₂ eW a b = orbitSumOf O₂ (M₂ eW) from rfl, heW_SW.2]
    exact Nat.cast_pos.mpr (orbit_card_pos G₂ O₂)
  obtain ⟨x₁_base, hx₁_E⟩ := exists_diag_one_of_idem (hQ1_01 eW) hE1_idem hpos1
  obtain ⟨y₂_base, hy₂_E⟩ := exists_diag_one_of_idem (hQ2_01 eW) hE2_idem hpos2
  let S₁ := {x : OrbitElem G₁ O₁ // Q₁ eW x x = 1}
  let S₂ := {y : OrbitElem G₂ O₂ // Q₂ eW y y = 1}
  let x₁ : S₁ := ⟨x₁_base, hx₁_E⟩
  let y₂ : S₂ := ⟨y₂_base, hy₂_E⟩
  obtain ⟨g₁, hg₁⟩ := Quotient.exact (x₁.1.2.trans r₁.2.symm)
  obtain ⟨u₁, hgu₁, hu₁_1, hu₁_2⟩ := hreal₁ g₁
  obtain ⟨g₂, hg₂⟩ := Quotient.exact (r₂.2.trans y₂.1.2.symm)
  obtain ⟨u₂, hgu₂, hu₂_1, hu₂_2⟩ := hreal₂ g₂
  let z : List (Fin 4) := eW ++ eStar ++ u₁ ++ eStar ++ w₀ ++ eStar ++ u₂ ++ eStar ++ eW
  have hz1 := hSW_mul eW u₁ heW_SW ⟨hu₁_1, hu₁_2⟩
  have hz2 := hSW_mul _ w₀ hz1.1 hSW_w₀
  have hz3 := hSW_mul _ u₂ hz2.1 ⟨hu₂_1, hu₂_2⟩
  have hz4 := hSW_mul _ eW hz3.1 heW_SW
  have hz_SW : SW z := hz4.1
  have hz_Q1_eq : Q₁ z = Q₁ eW * Q₁ z * Q₁ eW := by
    have hzd : Q₁ z = Q₁ eW * Q₁ u₁ * Q₁ w₀ * Q₁ u₂ * Q₁ eW := by
      simp only [z, hz4.2.1, hz3.2.1, hz2.2.1, hz1.2.1]
    rw [hzd]; simp only [← Matrix.mul_assoc, hE1_idem]; simp only [Matrix.mul_assoc, hE1_idem]
  have hz_Q2_eq : Q₂ z = Q₂ eW * Q₂ z * Q₂ eW := by
    have hzd : Q₂ z = Q₂ eW * Q₂ u₁ * Q₂ w₀ * Q₂ u₂ * Q₂ eW := by
      simp only [z, hz4.2.2, hz3.2.2, hz2.2.2, hz1.2.2]
    rw [hzd]; simp only [← Matrix.mul_assoc, hE2_idem]; simp only [Matrix.mul_assoc, hE2_idem]
  have hq1_le : (Q₁ z).rank ≤ (Q₁ eW).rank := by
    rw [hz_Q1_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  have hq2_le : (Q₂ z).rank ≤ (Q₂ eW).rank := by
    rw [hz_Q2_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  have hsum_z : (Q₁ eW).rank + (Q₂ eW).rank ≤ (Q₁ z).rank + (Q₂ z).rank := hrSW_le z hz_SW
  obtain ⟨π₁, hπ₁⟩ := idempotent_sandwich_perm (hQ1_01 eW) hE1_idem hz_Q1_eq (by omega)
    (fun t ht a b => by rw [← (hSW_rep z t ht hz_SW).2.1]; exact hQ1_01 _ a b)
  obtain ⟨π₂, hπ₂⟩ := idempotent_sandwich_perm (hQ2_01 eW) hE2_idem hz_Q2_eq (by omega)
    (fun t ht a b => by rw [← (hSW_rep z t ht hz_SW).2.2]; exact hQ2_01 _ a b)
  have hx₁_z_y₂ : Nonempty (M.Path (emb₁ x₁.1.1) (emb₂ y₂.1.1) (eStar ++ z ++ eStar)) := by
    obtain ⟨P1⟩ := h1_path eW x₁.1.1 x₁.1.1 x₁.2
    obtain ⟨P2⟩ := h1_path u₁ x₁.1.1 r₁.1 (by rw [hgu₁]; simp [permMat, hg₁])
    obtain ⟨P3⟩ := hr₁r₂
    obtain ⟨P4⟩ := h2_path u₂ r₂.1 y₂.1.1 (by rw [hgu₂]; simp [permMat, hg₂])
    obtain ⟨P5⟩ := h2_path eW y₂.1.1 y₂.1.1 y₂.2
    have hjoin : ∀ {a b c : σ} {v₁ v₂ : List (Fin 4)},
        Nonempty (M.Path a b (eStar ++ v₁ ++ eStar)) →
        Nonempty (M.Path b c (eStar ++ v₂ ++ eStar)) →
        Nonempty (M.Path a c (eStar ++ (v₁ ++ eStar ++ v₂) ++ eStar)) := by
      intro a b c v₁ v₂ ⟨pa⟩ ⟨pb⟩
      have h1 : Nonempty (M.Path a c ((eStar ++ v₁ ++ eStar) ++ (eStar ++ v₂ ++ eStar))) :=
        ⟨pathAppend pa pb⟩
      rw [← reachMat_apply_eq_true] at h1 ⊢
      have heq : reachMat M ((eStar ++ v₁ ++ eStar) ++ (eStar ++ v₂ ++ eStar)) =
          reachMat M (eStar ++ (v₁ ++ eStar ++ v₂) ++ eStar) := by
        simp only [reachMat_append, mul_assoc]
        congr 2
        rw [← mul_assoc (reachMat M eStar) (reachMat M eStar), heStar_idem]
      rwa [heq] at h1
    exact hjoin (hjoin (hjoin (hjoin ⟨P1⟩ ⟨P2⟩) ⟨P3⟩) ⟨P4⟩) ⟨P5⟩
  exact ida_from_two_perms M htrim hMFNFA eStar z heStar_idem
    (fun a : S₁ => emb₁ a.1.1) (fun b : S₂ => emb₂ b.1.1) π₁ π₂
    (fun t ht a b h1 => by
      apply h1_path _ a.1.1 b.1.1
      change Q₁ (repeatWord t (z ++ eStar)) a.1 b.1 = 1
      rw [(hSW_rep z t ht hz_SW).2.1, hπ₁ t ht a b, h1])
    (fun t ht a b h1 => by
      apply h2_path _ a.1.1 b.1.1
      change Q₂ (repeatWord t (z ++ eStar)) a.1 b.1 = 1
      rw [(hSW_rep z t ht hz_SW).2.2, hπ₂ t ht a b, h1])
    x₁ y₂ hx₁_z_y₂ (fun a b => hdisj a.1 b.1)

private theorem sum_bilinear_matrix_eq {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → ℝ) (A : β → β → ℝ) (F : β → α → ℝ) :
    ∑ a : β, ∑ b : β, (∑ r₁ : α, E r₁ a) * A a b * (∑ r₂ : α, F b r₂) =
    ∑ r₁ : α, ∑ r₂ : α, ∑ a : β, ∑ b : β, E r₁ a * A a b * F b r₂ := by
  have h1 : ∀ a b, (∑ r₁ : α, E r₁ a) * A a b * (∑ r₂ : α, F b r₂) =
      ∑ r₁ : α, ∑ r₂ : α, E r₁ a * A a b * F b r₂ := fun a b => by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
  simp_rw [h1]
  trans ∑ a : β, ∑ r₁ : α, ∑ b : β, ∑ r₂ : α, E r₁ a * A a b * F b r₂
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    trans ∑ a : β, ∑ r₂ : α, ∑ b : β, E r₁ a * A a b * F b r₂
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm

/-- Main structural orbit-family theorem for a trimmed FNFA `M` recognizing `hsLanguage m k`. -/
theorem exists_hs_orbit_family.{u} {σ : Type u} [Fintype σ]
    {m k : ℕ} (hk : 0 < k) (M : NFA (Fin 4) σ)
    (htrim : IsTrimmed M) (hMFNFA : IsFNFA M) (hMacc : M.accepts = hsLanguage m k) :
    ∃ (ι : Type u) (_ : Fintype ι)
      (scc : ι → SCC M) (_ : ∀ i : ι, Fintype (sccStates M (scc i)))
      (card : ι → ℕ)
      (uVec vVec : ∀ i : ι, sccStates M (scc i) → ℝ),
      (∑ i : ι, (card i : ℝ) ≤ (Fintype.card σ : ℝ)) ∧
      (∀ i : ι, card i ≤ Fintype.card σ) ∧
      (∀ (i : ι) (a : sccStates M (scc i)), 0 ≤ uVec i a ∧ uVec i a ≤ (card i : ℝ)) ∧
      (∀ (i : ι) (b : sccStates M (scc i)), 0 ≤ vVec i b ∧ vVec i b ≤ (card i : ℝ)) ∧
      (∀ (i : ι) (W : Block m k),
        let f := ∑ a : sccStates M (scc i), ∑ b : sccStates M (scc i),
          uVec i a *
            ((sccMatrix M (scc i) ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) : ℝ) *
            vVec i b
        f ≤ (card i : ℝ) ∧ (IsBadBlock W → f = (card i : ℝ))) ∧
      (∀ W : Block m k, IsGoodBlock W →
        ∃ i : ι,
          ∑ a : sccStates M (scc i), ∑ b : sccStates M (scc i),
            uVec i a *
              ((sccMatrix M (scc i) ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) :
                ℝ) *
              vVec i b ≤ (card i : ℝ) - 1) := by
  classical
  have : Fintype (SCC M) := Fintype.ofFinite (SCC M)
  have hMPNFA : IsPNFA M := hMFNFA.isPNFA
  have hloop : ∀ s w, pathCount M s s w ≤ 1 := pathCount_self_le_one_of_isPNFA htrim hMPNFA
  -- Step 1: Surviving SCCs and common killer bad word `U_kill`.
  let Surv (C : SCC M) : Prop := ∀ u : List (Fin 4), IsBadWord m k u → sccMatrix M C u ≠ 0
  let SurvSCC := {C : SCC M // Surv C}
  have hU_kill_ex : ∃ u : List (Fin 4), IsBadWord m k u ∧
      ∀ C : SCC M, ¬ Surv C → sccMatrix M C u = 0 := by
    obtain ⟨W₀, hW₀⟩ := exists_badBlock m k hk
    have hkill_list : ∀ L : List (SCC M), ∃ u : List (Fin 4), IsBadWord m k u ∧
        ∀ C ∈ L, ¬ Surv C → sccMatrix M C u = 0 := by
      intro L
      induction L with
      | nil => exact ⟨encBlock W₀, isBadWord_single hW₀, fun _ h => by simp at h⟩
      | cons C L ih =>
        obtain ⟨u, hu_bad, hu_kill⟩ := ih
        by_cases hC : Surv C
        · refine ⟨u, hu_bad, fun C' hmem hnot => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd hC hnot
          · exact hu_kill C' hmem' hnot
        · have hex : ∃ z, ∃ (_ : IsBadWord m k z), sccMatrix M C z = 0 := by
            simp only [Surv, not_forall, not_not] at hC; exact hC
          obtain ⟨z, hz_bad, hz0⟩ := hex
          refine ⟨u ++ z, isBadWord_append hu_bad hz_bad, fun C' hmem hnot => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [sccMatrix_append, hz0, Matrix.mul_zero]
          · rw [sccMatrix_append, hu_kill C' hmem' hnot, Matrix.zero_mul]
    obtain ⟨u, hu_bad, hu_kill⟩ := hkill_list (Finset.univ : Finset (SCC M)).toList
    exact ⟨u, hu_bad, fun C hnot => hu_kill C (by simp) hnot⟩
  obtain ⟨U_kill, hU_kill_bad, hU_kill_zero⟩ := hU_kill_ex
  -- Step 2: Minimal-rank bad word containing `U_kill`, raised to reachability-idempotent `eStar`.
  let totalRank (u : List (Fin 4)) : ℕ := ∑ C : SurvSCC, (sccMatrix M C.1 u).rank
  let IsGoodCand (u : List (Fin 4)) : Prop :=
    IsBadWord m k u ∧ ∀ C : SCC M, ¬ Surv C → sccMatrix M C u = 0
  have hcand_ex : ∃ n : ℕ, ∃ u : List (Fin 4), IsGoodCand u ∧ totalRank u = n :=
    ⟨totalRank U_kill, U_kill, ⟨hU_kill_bad, hU_kill_zero⟩, rfl⟩
  let rMin := Nat.find hcand_ex
  obtain ⟨u_min, ⟨hu_min_bad, hu_min_kill⟩, hu_min_rank⟩ := Nat.find_spec hcand_ex
  have hrMin_le : ∀ u : List (Fin 4), IsGoodCand u → rMin ≤ totalRank u := fun u hu =>
    Nat.find_min' hcand_ex ⟨u, hu, rfl⟩
  obtain ⟨t_idem, ht_pos, ht_idem⟩ := exists_idempotent_pow (reachMat M u_min)
  let eStar : List (Fin 4) := repeatWord t_idem u_min
  have heStar_bad : IsBadWord m k eStar := isBadWord_repeatWord hu_min_bad ht_pos
  have heStar_kill : ∀ C : SCC M, ¬ Surv C → sccMatrix M C eStar = 0 := by
    intro C hnot
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht_pos
    simp only [eStar, repeatWord_succ, sccMatrix_append, hu_min_kill C hnot, Matrix.zero_mul]
  have heStar_reach_idem : reachMat M eStar * reachMat M eStar = reachMat M eStar := by
    simp only [eStar, reachMat_repeatWord]; exact ht_idem
  have heStar_scc_idem : ∀ C : SCC M,
      sccMatrix M C eStar * sccMatrix M C eStar = sccMatrix M C eStar := by
    intro C
    rw [← sccMatrix_append]
    ext p q
    have h1 := sccMatrix_zero_or_one hloop C (eStar ++ eStar) p q
    have h2 := sccMatrix_zero_or_one hloop C eStar p q
    have hp_iff : ∀ w : List (Fin 4),
        sccMatrix M C w p q = 1 ↔ Nonempty (M.Path p.1 q.1 w) := fun w => by
      rw [sccMatrix_apply, ← pathCount_pos_iff_nonempty]
      have hle := scc_pathCount_le_one hloop (sccOf_eq_iff.mp (p.2.trans q.2.symm)) w
      constructor
      · intro h; have : pathCount M p.1 q.1 w = 1 := Nat.cast_injective h; omega
      · intro h; have h1' : pathCount M p.1 q.1 w = 1 := by omega
        rw [h1']; norm_num
    have hiff : sccMatrix M C (eStar ++ eStar) p q = 1 ↔ sccMatrix M C eStar p q = 1 := by
      rw [hp_iff, hp_iff, ← reachMat_apply_eq_true, ← reachMat_apply_eq_true, reachMat_append,
        heStar_reach_idem]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; linarith
    · exfalso; have := hiff.mp h1; linarith
    · rw [h1, h2]
  have heStar_rank : totalRank eStar = rMin := by
    have hle : totalRank eStar ≤ totalRank u_min := Finset.sum_le_sum fun C _ => by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht_pos
      simp only [eStar, repeatWord_succ, sccMatrix_append]
      exact Matrix.rank_mul_le_left _ _
    have hge : rMin ≤ totalRank eStar := hrMin_le eStar ⟨heStar_bad, heStar_kill⟩
    omega
  -- Step 3: Factorization `E_C = A_C * B_C` and permutation group `G_C`.
  let E_C (C : SurvSCC) : Matrix (sccStates M C.1) (sccStates M C.1) ℚ := sccMatrix M C.1 eStar
  let R_C (C : SurvSCC) : Type _ := {p : sccStates M C.1 // E_C C p p = 1}
  let A_C (C : SurvSCC) : Matrix (sccStates M C.1) (R_C C) ℚ := Matrix.of fun i p => E_C C i p.1
  let B_C (C : SurvSCC) : Matrix (R_C C) (sccStates M C.1) ℚ := Matrix.of fun p j => E_C C p.1 j
  have hfact : ∀ C : SurvSCC,
      (E_C C).rank = Fintype.card (R_C C) ∧ B_C C * A_C C = 1 ∧ A_C C * B_C C = E_C C := fun C =>
    zero_one_idempotent_factorization (sccMatrix_zero_or_one hloop C.1 eStar)
      (heStar_scc_idem C.1)
  let M_C (C : SurvSCC) (w : List (Fin 4)) : Matrix (R_C C) (R_C C) ℚ :=
    B_C C * sccMatrix M C.1 w * A_C C
  have hMC_apply : ∀ (C : SurvSCC) (w : List (Fin 4)) (p q : R_C C),
      M_C C w p q = sccMatrix M C.1 (eStar ++ w ++ eStar) p.1 q.1 := by
    intro C w p q
    have h1 : B_C C * sccMatrix M C.1 w * A_C C =
        Matrix.of fun r₁ r₂ : R_C C => (E_C C * sccMatrix M C.1 w * E_C C) r₁.1 r₂.1 := by
      ext r₁ r₂; simp only [Matrix.mul_apply, A_C, B_C, Matrix.of_apply, Finset.sum_mul]
    have h2 : E_C C * sccMatrix M C.1 w * E_C C = sccMatrix M C.1 (eStar ++ w ++ eStar) := by
      simp only [E_C, sccMatrix_append]
    rw [show M_C C w p q = (B_C C * sccMatrix M C.1 w * A_C C) p q from rfl, h1, h2]; rfl
  have hMC_01 : ∀ (C : SurvSCC) (w : List (Fin 4)) (p q : R_C C),
      M_C C w p q = 0 ∨ M_C C w p q = 1 := fun C w p q => by
    rw [hMC_apply]; exact sccMatrix_zero_or_one hloop C.1 _ p.1 q.1
  have hMC_mul : ∀ (C : SurvSCC) (w₁ w₂ : List (Fin 4)),
      M_C C w₁ * M_C C w₂ = M_C C (w₁ ++ eStar ++ w₂) := by
    intro C w₁ w₂
    calc M_C C w₁ * M_C C w₂
        = B_C C * sccMatrix M C.1 w₁ * (A_C C * B_C C) * sccMatrix M C.1 w₂ * A_C C := by
          simp only [M_C, Matrix.mul_assoc]
      _ = B_C C * (sccMatrix M C.1 w₁ * E_C C * sccMatrix M C.1 w₂) * A_C C := by
          rw [(hfact C).2.2]; simp only [Matrix.mul_assoc]
      _ = M_C C (w₁ ++ eStar ++ w₂) := by simp only [M_C, E_C, sccMatrix_append]
  have hMC_eStar : ∀ C : SurvSCC, M_C C eStar = 1 := by
    intro C
    calc M_C C eStar = B_C C * E_C C * A_C C := rfl
      _ = B_C C * (A_C C * B_C C) * A_C C := by rw [(hfact C).2.2]
      _ = (B_C C * A_C C) * (B_C C * A_C C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(hfact C).2.1, Matrix.mul_one]
  have hMC_pad_right : ∀ (C : SurvSCC) (w : List (Fin 4)), M_C C (w ++ eStar) = M_C C w := by
    intro C w
    calc M_C C (w ++ eStar)
        = B_C C * sccMatrix M C.1 w * E_C C * A_C C := by
          simp only [M_C, E_C, sccMatrix_append, Matrix.mul_assoc]
      _ = B_C C * sccMatrix M C.1 w * (A_C C * B_C C) * A_C C := by rw [(hfact C).2.2]
      _ = M_C C w * (B_C C * A_C C) := by simp only [M_C, Matrix.mul_assoc]
      _ = M_C C w := by rw [(hfact C).2.1, Matrix.mul_one]
  have hMC_repeat : ∀ (C : SurvSCC) (w : List (Fin 4)) (t : ℕ), 1 ≤ t →
      M_C C (repeatWord t (w ++ eStar)) = (M_C C w) ^ t := by
    intro C w t ht
    induction t, ht using Nat.le_induction with
    | base => rw [repeatWord_one, pow_one, hMC_pad_right]
    | succ t _ ih =>
      rw [repeatWord_succ, pow_succ', ← ih, ← hMC_mul]
  have hMC_bad_perm : ∀ (C : SurvSCC) (u : List (Fin 4)), IsBadWord m k u →
      ∃ π : Equiv.Perm (R_C C), M_C C u = permMat π := by
    intro C u hu
    have hcand : IsGoodCand (eStar ++ u ++ eStar) := by
      refine ⟨isBadWord_append (isBadWord_append heStar_bad hu) heStar_bad, fun C' hnot => ?_⟩
      simp only [sccMatrix_append, heStar_kill C' hnot, Matrix.zero_mul]
    have hrank_le : ∀ C' : SurvSCC,
        (sccMatrix M C'.1 (eStar ++ u ++ eStar)).rank ≤ (E_C C').rank := by
      intro C'; simp only [sccMatrix_append]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
    have hsum_ge : totalRank eStar ≤ totalRank (eStar ++ u ++ eStar) := by
      rw [heStar_rank]; exact hrMin_le _ hcand
    have hrank_eq : (sccMatrix M C.1 (eStar ++ u ++ eStar)).rank = (E_C C).rank := by
      by_contra hne
      have hlt_sum : ∑ C' : SurvSCC, (sccMatrix M C'.1 (eStar ++ u ++ eStar)).rank <
          ∑ C' : SurvSCC, (E_C C').rank :=
        Finset.sum_lt_sum (fun C' _ => hrank_le C') ⟨C, Finset.mem_univ C,
          lt_of_le_of_ne (hrank_le C) hne⟩
      change ∑ C' : SurvSCC, (E_C C').rank ≤
        ∑ C' : SurvSCC, (sccMatrix M C'.1 (eStar ++ u ++ eStar)).rank at hsum_ge
      omega
    have hM_rank : (M_C C u).rank = Fintype.card (R_C C) := by
      have hfac_eq : A_C C * M_C C u * B_C C = sccMatrix M C.1 (eStar ++ u ++ eStar) := by
        calc A_C C * M_C C u * B_C C
            = (A_C C * B_C C) * sccMatrix M C.1 u * (A_C C * B_C C) := by
              simp only [M_C, Matrix.mul_assoc]
          _ = E_C C * sccMatrix M C.1 u * E_C C := by rw [(hfact C).2.2]
          _ = sccMatrix M C.1 (eStar ++ u ++ eStar) := by simp only [E_C, sccMatrix_append]
      have h1 : (sccMatrix M C.1 (eStar ++ u ++ eStar)).rank ≤ (M_C C u).rank := by
        rw [← hfac_eq]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      have h2 : (M_C C u).rank ≤ Fintype.card (R_C C) := matrix_rank_le_card (M_C C u)
      have h3 : (E_C C).rank = Fintype.card (R_C C) := (hfact C).1
      omega
    obtain ⟨π, hπ⟩ := isPermMatrix_of_fullRank_zero_one_powers hM_rank
      (fun t ht p q => by rw [← hMC_repeat C u t ht]; exact hMC_01 C _ p q)
    exact ⟨π, by ext p q; exact hπ p q⟩
  let G_C (C : SurvSCC) : Subgroup (Equiv.Perm (R_C C)) :=
    { carrier := {π | ∃ u : List (Fin 4), IsBadWord m k u ∧ M_C C u = permMat π}
      one_mem' := ⟨eStar, heStar_bad, by rw [hMC_eStar, permMat_one]⟩
      mul_mem' := by
        rintro π₁ π₂ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩
        refine ⟨u₂ ++ eStar ++ u₁, isBadWord_append (isBadWord_append hu₂ heStar_bad) hu₁, ?_⟩
        rw [← hMC_mul, h₂, h₁, permMat_mul]
      inv_mem' := by
        rintro π ⟨u, hu, hπ⟩
        let N := Fintype.card (Equiv.Perm (R_C C))
        have hNpos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨1⟩
        by_cases hN1 : N = 1
        · have h1 : π = 1 := by
            have : Subsingleton (Equiv.Perm (R_C C)) :=
              Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact Subsingleton.elim π 1
          rw [h1, inv_one]; exact ⟨eStar, heStar_bad, by rw [hMC_eStar, permMat_one]⟩
        · have hN2 : 1 ≤ N - 1 := by omega
          refine ⟨repeatWord (N - 1) (u ++ eStar),
            isBadWord_repeatWord (isBadWord_append hu heStar_bad) hN2, ?_⟩
          rw [hMC_repeat C u (N - 1) hN2, hπ, permMat_pow]
          congr 1
          exact eq_inv_of_mul_eq_one_right (by
            rw [← pow_succ', Nat.sub_add_cancel hNpos, pow_card_eq_one]) }
  have horbitSum_bad : ∀ (C : SurvSCC) (O : OrbitIdx (G_C C)) (u : List (Fin 4)),
      IsBadWord m k u → orbitSumOf O (M_C C u) = (Fintype.card (OrbitElem (G_C C) O) : ℚ) := by
    intro C O u hu
    obtain ⟨π, hπ⟩ := hMC_bad_perm C u hu
    let g : G_C C := ⟨π, ⟨u, hu, hπ⟩⟩
    change ∑ a : OrbitElem (G_C C) O, ∑ b : OrbitElem (G_C C) O, orbitMat O (M_C C u) a b = _
    calc ∑ a : OrbitElem (G_C C) O, ∑ b : OrbitElem (G_C C) O, orbitMat O (M_C C u) a b
        = ∑ _a : OrbitElem (G_C C) O, (1 : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single ⟨g.1 a.1, orbitElem_mem_action (G_C C) g a⟩]
          · simp [orbitMat, hπ, permMat, g]
          · intro b _ hb
            have hne : g.1 a.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm)
            simp [orbitMat, hπ, permMat, g, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (Fintype.card (OrbitElem (G_C C) O) : ℚ) := by simp
  have horbitSum_le : ∀ (C : SurvSCC) (O : OrbitIdx (G_C C)) (w : List (Fin 4)),
      orbitSumOf O (M_C C w) ≤ (Fintype.card (OrbitElem (G_C C) O) : ℚ) := fun C O w =>
    orbitSum_le_card_of_action O (M_C C) eStar (hMC_01 C) (hMC_mul C)
      (fun g => by obtain ⟨u, _, hu⟩ := g.2; exact ⟨u, hu⟩) w
  -- Step 4: Good-block deficit via `not_full_both_orbits_ida`.
  have hpath_of_MC : ∀ {C : SurvSCC} {w : List (Fin 4)} {a b : R_C C},
      M_C C w a b = 1 → Nonempty (M.Path a.1.1 b.1.1 (eStar ++ w ++ eStar)) := by
    intro C w a b h1
    rw [hMC_apply, sccMatrix_apply] at h1
    have : pathCount M a.1.1 b.1.1 (eStar ++ w ++ eStar) = 1 := Nat.cast_injective h1
    exact (pathCount_pos_iff_nonempty _ _ _ _).mp (by omega)
  have hgood_deficit : ∀ W : Block m k, IsGoodBlock W →
      ∃ (C : SurvSCC) (O : OrbitIdx (G_C C)),
        orbitSumOf O (M_C C (encBlock W)) ≤ (Fintype.card (OrbitElem (G_C C) O) : ℚ) - 1 := by
    intro W hgood
    have hmem : eStar ++ encBlock W ++ eStar ∈ M.accepts := by
      rw [hMacc]; exact mem_hsLanguage_of_good_middle heStar_bad heStar_bad hgood
    rw [NFA.accepts_iff_exists_path] at hmem
    obtain ⟨q₀, hq₀, qf, hqf, ⟨path⟩⟩ := hmem
    have hmem_eval : qf ∈ M.evalFrom {q₀} (eStar ++ encBlock W ++ eStar) :=
      NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨path⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hmem_eval
    obtain ⟨b₀, hb₀, hbf⟩ := hmem_eval
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hb₀
    obtain ⟨a₀, hq₀a, ha₀b⟩ := hb₀
    obtain ⟨p₀, hq₀p, hpp, hpa⟩ := exists_fixed_point_of_reachMat_idem M heStar_reach_idem
      (NFA.mem_evalFrom_iff_nonempty_path.mp hq₀a)
    obtain ⟨q₁, hbq, hqq, hqqf⟩ := exists_fixed_point_of_reachMat_idem M heStar_reach_idem
      (NFA.mem_evalFrom_iff_nonempty_path.mp hbf)
    have hfixed_surv : ∀ s : σ, Nonempty (M.Path s s eStar) →
        ∃ hs : Surv (sccOf M s), E_C ⟨sccOf M s, hs⟩ ⟨s, rfl⟩ ⟨s, rfl⟩ = 1 := by
      intro s hss
      have hpos : 0 < pathCount M s s eStar := (pathCount_pos_iff_nonempty M s s eStar).mpr hss
      have hsurv : Surv (sccOf M s) := by
        by_contra hnot
        have h0 : sccMatrix M (sccOf M s) eStar ⟨s, rfl⟩ ⟨s, rfl⟩ = 0 := by
          rw [heStar_kill (sccOf M s) hnot]; rfl
        rw [sccMatrix_apply] at h0
        have : pathCount M s s eStar = 0 := Nat.cast_injective h0; omega
      refine ⟨hsurv, ?_⟩
      rcases sccMatrix_zero_or_one hloop (sccOf M s) eStar ⟨s, rfl⟩ ⟨s, rfl⟩ with h0 | h1
      · exfalso; rw [sccMatrix_apply] at h0
        have : pathCount M s s eStar = 0 := Nat.cast_injective h0; omega
      · exact h1
    obtain ⟨hp_surv, hp_E⟩ := hfixed_surv p₀ hpp
    obtain ⟨hq_surv, hq_E⟩ := hfixed_surv q₁ hqq
    let C₁ : SurvSCC := ⟨sccOf M p₀, hp_surv⟩
    let C₂ : SurvSCC := ⟨sccOf M q₁, hq_surv⟩
    let r₁ : R_C C₁ := ⟨⟨p₀, rfl⟩, hp_E⟩
    let r₂ : R_C C₂ := ⟨⟨q₁, rfl⟩, hq_E⟩
    let O₁ : OrbitIdx (G_C C₁) := Quotient.mk (orbitSetoid (G_C C₁)) r₁
    let O₂ : OrbitIdx (G_C C₂) := Quotient.mk (orbitSetoid (G_C C₂)) r₂
    have hdisj_O : ∀ (x : OrbitElem (G_C C₁) O₁) (y : OrbitElem (G_C C₂) O₂),
        x.1.1.1 ≠ y.1.1.1 := by
      intro x y heq
      obtain ⟨g₁, hg₁⟩ := Quotient.exact (show Quotient.mk _ r₁ = Quotient.mk _ x.1 from x.2.symm)
      obtain ⟨u, hu, hgu⟩ := g₁.2
      obtain ⟨g₂, hg₂⟩ := Quotient.exact (show Quotient.mk _ y.1 = Quotient.mk _ r₂ from y.2)
      obtain ⟨v, hv, hgv⟩ := g₂.2
      obtain ⟨p_rx⟩ := hpath_of_MC (show M_C C₁ u r₁ x.1 = 1 by rw [hgu]; simp [permMat, hg₁])
      obtain ⟨p_yr⟩ := hpath_of_MC (show M_C C₂ v y.1 r₂ = 1 by rw [hgv]; simp [permMat, hg₂])
      obtain ⟨p_0r⟩ := hq₀p; obtain ⟨p_rf⟩ := hqqf
      rw [← heq] at p_yr
      have hacc_w : (eStar ++ (eStar ++ u ++ eStar)) ++ ((eStar ++ v ++ eStar) ++ eStar) ∈
          M.accepts := by
        rw [NFA.accepts_iff_exists_path]
        exact ⟨q₀, hq₀, qf, hqf, ⟨pathAppend (pathAppend p_0r p_rx) (pathAppend p_yr p_rf)⟩⟩
      rw [hMacc] at hacc_w
      have hbad1 := isBadWord_append (isBadWord_append heStar_bad hu) heStar_bad
      have hbad2 := isBadWord_append (isBadWord_append heStar_bad hv) heStar_bad
      exact not_mem_hsLanguage_of_isBadWord
        (isBadWord_append (isBadWord_append heStar_bad hbad1) (isBadWord_append hbad2 heStar_bad))
        hacc_w
    have hfull_of_gt : ∀ (C : SurvSCC) (O : OrbitIdx (G_C C)) (w : List (Fin 4)),
        (Fintype.card (OrbitElem (G_C C) O) : ℚ) - 1 < orbitSumOf O (M_C C w) →
        orbitSumOf O (M_C C w) = (Fintype.card (OrbitElem (G_C C) O) : ℚ) := by
      intro C O w hgt
      have hle := horbitSum_le C O w
      let n : ℕ := ∑ a : OrbitElem (G_C C) O, ∑ b : OrbitElem (G_C C) O,
        if orbitMat O (M_C C w) a b = 1 then 1 else 0
      have hn : orbitSumOf O (M_C C w) = (n : ℚ) := by
        simp only [orbitSumOf, n, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rcases hMC_01 C w a.1 b.1 with h | h <;> simp [orbitMat, h]
      rw [hn] at hle hgt ⊢
      have h1 : n ≤ Fintype.card (OrbitElem (G_C C) O) := by exact_mod_cast hle
      have h2 : Fintype.card (OrbitElem (G_C C) O) - 1 < n := by
        have : ((Fintype.card (OrbitElem (G_C C) O) - 1 : ℕ) : ℚ) < (n : ℚ) := by
          rw [Nat.cast_sub (orbit_card_pos (G_C C) O), Nat.cast_one]; exact hgt
        exact_mod_cast this
      exact_mod_cast (show n = Fintype.card (OrbitElem (G_C C) O) by omega)
    by_contra hno
    push Not at hno
    have hpq : Nonempty (M.Path p₀ q₁ (eStar ++ encBlock W ++ eStar)) := by
      obtain ⟨p1⟩ := hpa
      obtain ⟨p2⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp ha₀b
      obtain ⟨p3⟩ := hbq
      exact ⟨pathAppend (pathAppend p1 p2) p3⟩
    exact not_full_both_orbits_ida M htrim hMFNFA eStar (encBlock W) heStar_reach_idem
      (fun r => r.1.1) (fun r => r.1.1) (M_C C₁) (M_C C₂)
      (hMC_01 C₁) (hMC_01 C₂) (hMC_mul C₁) (hMC_mul C₂)
      (hMC_eStar C₁) (hMC_eStar C₂) (hMC_pad_right C₁) (hMC_pad_right C₂)
      (fun w a b h => hpath_of_MC h) (fun w a b h => hpath_of_MC h)
      (G_C C₁) (G_C C₂) O₁ O₂
      (fun g => by
        obtain ⟨u, hu, hgu⟩ := g.2
        exact ⟨u, hgu, horbitSum_bad C₁ O₁ u hu, horbitSum_bad C₂ O₂ u hu⟩)
      (fun g => by
        obtain ⟨u, hu, hgu⟩ := g.2
        exact ⟨u, hgu, horbitSum_bad C₁ O₁ u hu, horbitSum_bad C₂ O₂ u hu⟩)
      ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ hpq hdisj_O
      (hfull_of_gt C₁ O₁ (encBlock W) (hno C₁ O₁))
      (hfull_of_gt C₂ O₂ (encBlock W) (hno C₂ O₂))
  -- Step 5: Package into the finite sigma family `ι = Σ C : SurvSCC, OrbitIdx (G_C C)`.
  let ι := Σ C : SurvSCC, OrbitIdx (G_C C)
  let scc : ι → SCC M := fun i => i.1.1
  let card : ι → ℕ := fun i => Fintype.card (OrbitElem (G_C i.1) i.2)
  let uVec : ∀ i : ι, sccStates M (scc i) → ℝ := fun i a =>
    ∑ r₁ : OrbitElem (G_C i.1) i.2, ((E_C i.1 r₁.1.1 a : ℚ) : ℝ)
  let vVec : ∀ i : ι, sccStates M (scc i) → ℝ := fun i b =>
    ∑ r₂ : OrbitElem (G_C i.1) i.2, ((sccMatrix M (scc i) ([3] ++ eStar) b r₂.1.1 : ℚ) : ℝ)
  have hbilin : ∀ (i : ι) (W : Block m k),
      ∑ a : sccStates M (scc i), ∑ b : sccStates M (scc i),
        uVec i a *
          ((sccMatrix M (scc i) ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) : ℝ) *
          vVec i b =
      (orbitSumOf i.2 (M_C i.1 (encBlock W)) : ℝ) := by
    intro ⟨C, O⟩ W
    have hblock : ∀ r₁ r₂ : OrbitElem (G_C C) O,
        ((orbitMat O (M_C C (encBlock W)) r₁ r₂ : ℚ) : ℝ) =
        ∑ a : sccStates M C.1, ∑ b : sccStates M C.1,
          ((E_C C r₁.1.1 a : ℚ) : ℝ) *
            ((sccMatrix M C.1 ((List.finRange k).flatMap fun j => encPair (W j)) a b : ℚ) : ℝ) *
            ((sccMatrix M C.1 ([3] ++ eStar) b r₂.1.1 : ℚ) : ℝ) := by
      intro r₁ r₂
      change ((M_C C (encBlock W) r₁.1 r₂.1 : ℚ) : ℝ) = _
      rw [hMC_apply]
      have hcat : eStar ++ encBlock W ++ eStar =
          eStar ++ ((List.finRange k).flatMap fun j => encPair (W j)) ++ ([3] ++ eStar) := by
        simp [encBlock_eq, List.append_assoc]
      rw [hcat, sccMatrix_append, sccMatrix_append]
      simp only [Matrix.mul_apply, E_C, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [sum_bilinear_matrix_eq]
    simp only [orbitSumOf, Rat.cast_sum, hblock, scc]
  refine ⟨ι, inferInstance, scc, fun _ => inferInstance, card, uVec, vVec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnat : ∑ i : ι, card i ≤ Fintype.card σ := by
      rw [Fintype.sum_sigma]
      have hperC : ∀ C : SurvSCC,
          ∑ O : OrbitIdx (G_C C), Fintype.card (OrbitElem (G_C C) O) = Fintype.card (R_C C) := by
        intro C; rw [← Fintype.card_sigma]
        exact Fintype.card_congr
          { toFun := fun ⟨_, r⟩ => r.1
            invFun := fun r => ⟨Quotient.mk _ r, ⟨r, rfl⟩⟩
            left_inv := fun ⟨_, ⟨_, hr⟩⟩ => by subst hr; rfl
            right_inv := fun _ => rfl }
      simp_rw [card, hperC]
      calc ∑ C : SurvSCC, Fintype.card (R_C C)
          ≤ ∑ C : SurvSCC, Fintype.card (sccStates M C.1) :=
            Finset.sum_le_sum fun C _ => Fintype.card_subtype_le _
        _ ≤ ∑ C : SCC M, Fintype.card (sccStates M C) := by
            let f : SurvSCC → SCC M := Subtype.val
            rw [← Finset.sum_image (f := fun C => Fintype.card (sccStates M C))
              (fun _ _ _ _ h => Subtype.ext h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Nat.zero_le _
        _ = Fintype.card σ := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr
              { toFun := fun ⟨_, q⟩ => q.1
                invFun := fun q => ⟨sccOf M q, ⟨q, rfl⟩⟩
                left_inv := fun ⟨_, ⟨_, hq⟩⟩ => by subst hq; rfl
                right_inv := fun _ => rfl }
    exact_mod_cast hnat
  · intro ⟨C, O⟩
    exact (Fintype.card_subtype_le _).trans ((Fintype.card_subtype_le _).trans
      (Fintype.card_subtype_le _))
  · intro ⟨C, O⟩ a
    refine ⟨Finset.sum_nonneg fun r₁ _ => ?_, ?_⟩
    · rcases sccMatrix_zero_or_one hloop C.1 eStar r₁.1.1 a with h | h <;> simp [E_C, h]
    · calc uVec ⟨C, O⟩ a ≤ ∑ _r₁ : OrbitElem (G_C C) O, (1 : ℝ) := Finset.sum_le_sum fun r₁ _ => by
            rcases sccMatrix_zero_or_one hloop C.1 eStar r₁.1.1 a with h | h <;> simp [E_C, h]
        _ = (card ⟨C, O⟩ : ℝ) := by simp [card]
  · intro ⟨C, O⟩ b
    refine ⟨Finset.sum_nonneg fun r₂ _ => ?_, ?_⟩
    · rcases sccMatrix_zero_or_one hloop C.1 (3 :: eStar) b r₂.1.1 with h | h <;> simp [scc, h]
    · calc vVec ⟨C, O⟩ b ≤ ∑ _r₂ : OrbitElem (G_C C) O, (1 : ℝ) := Finset.sum_le_sum fun r₂ _ => by
            rcases sccMatrix_zero_or_one hloop C.1 (3 :: eStar) b r₂.1.1 with h | h <;>
              simp [scc, h]
        _ = (card ⟨C, O⟩ : ℝ) := by simp [card]
  · intro i W
    dsimp only
    rw [hbilin i W]
    refine ⟨by exact_mod_cast horbitSum_le i.1 i.2 (encBlock W), fun hbad => ?_⟩
    exact_mod_cast horbitSum_bad i.1 i.2 (encBlock W) (isBadWord_single hbad)
  · intro W hgood
    obtain ⟨C, O, hdef⟩ := hgood_deficit W hgood
    refine ⟨⟨C, O⟩, ?_⟩
    rw [hbilin ⟨C, O⟩ W]
    exact_mod_cast hdef

end BadBlockOrbits

end Papers.arxiv_2301_03708
