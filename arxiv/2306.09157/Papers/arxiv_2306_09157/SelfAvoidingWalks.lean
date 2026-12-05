module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs
public import Papers.arxiv_2306_09157.RandomWalkMixing

/-!
# Self-Avoiding Random Walks in Expanders (Section 3.4)

This module proves the self-avoiding random-walk lower bound of Section 3.4 of
Draganić–Methuku–Munhá Correia–Sudakov (2024), *Cycles with many chords*:

* `sawBeta`, `avoidsInFirstSteps`, and `alphaAvoid`: the constant `β = 10⁻²⁸`, the avoidance
  event `E_A^v`, and the worst-case avoidance probability `α_v(A)`.
* `claim_bad_set`: upper bound on vertices from which a length-`k` walk hits `A` with
  probability at least `β`.
* `claim_selfavoidingkwalk`: lower bound `1 - 200 k² / Δ(G)` on the probability that a
  length-`k` walk is self-avoiding and avoids a set `S` of size at most `k`.
* `lemma_good_set`: lower bound on the size and `k`-step hitting probability of the set of
  vertices with large `α_v(A)`.
* `thm_self_avoiding`: exponential lower bound on the probability that a random walk of length
  `ℓ ≤ β² n / (10⁶ k)` in a `100`-almost-regular graph with mixing time `k` is self-avoiding.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

section Definitions

variable {V : Type*}

/-- The constant `β = 10⁻²⁸` used in the self-avoiding random-walk lower bound. -/
noncomputable def sawBeta : ℝ := (10 : ℝ) ^ (-28 : ℤ)

theorem sawBeta_def : sawBeta = (10 : ℝ) ^ (-28 : ℤ) := by
  rfl

theorem sawBeta_pos : 0 < sawBeta := by
  rw [sawBeta_def]
  positivity

/-- The event `E_A^v` that a length-`k` walk trajectory `w` avoids the vertex set `A` in its
first `k` positive steps (`w 1, ..., w k ∉ A`). -/
def avoidsInFirstSteps (k : ℕ) (A : Finset V) (w : Fin (k + 1) → V) : Prop :=
  ∀ i : Fin k, w i.succ ∉ A

theorem avoidsInFirstSteps_def (k : ℕ) (A : Finset V) (w : Fin (k + 1) → V) :
    avoidsInFirstSteps k A w = (∀ i : Fin k, w i.succ ∉ A) := by
  rfl

@[simp]
theorem avoidsInFirstSteps_iff (k : ℕ) (A : Finset V) (w : Fin (k + 1) → V) :
    avoidsInFirstSteps k A w ↔ ∀ i : Fin k, w i.succ ∉ A := by
  rfl

/-- The minimum avoidance probability `α_v(A) = min_{|S| = k} P[E_{A ∪ S}^v]` for a length-`k`
random walk starting at `v`. -/
noncomputable def alphaAvoid [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) (A : Finset V) : ℝ :=
  sInf ((fun S : Finset V => rwProb G v k (avoidsInFirstSteps k (A ∪ S))) ''
    {S : Finset V | S.card = k})

theorem alphaAvoid_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) (A : Finset V) :
    alphaAvoid G k v A =
      sInf ((fun S : Finset V => rwProb G v k (avoidsInFirstSteps k (A ∪ S))) ''
        {S : Finset V | S.card = k}) := by
  rfl

/-- If `k ≤ |V|` and `|S| ≤ k`, then `α_v(A) ≤ P[E_{A ∪ S}^v]`. -/
theorem alphaAvoid_le_of_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) (v : V) (A S : Finset V)
    (hS : S.card ≤ k) :
    alphaAvoid G k v A ≤ rwProb G v k (avoidsInFirstSteps k (A ∪ S)) := by
  have hSc : k - S.card ≤ Sᶜ.card := by
    have hsum := Finset.card_add_card_compl S
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hSc
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun x hxS hxR =>
    (Finset.mem_compl.mp (hRsub hxR)) hxS
  let T : Finset V := S ∪ R
  have hTcard : T.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  have hle1 : alphaAvoid G k v A ≤ rwProb G v k (avoidsInFirstSteps k (A ∪ T)) := by
    rw [alphaAvoid_def]
    refine csInf_le (Set.toFinite _).bddBelow ?_
    exact ⟨T, hTcard, rfl⟩
  refine hle1.trans (rwProb_mono G v k fun w hw i => ?_)
  have hi := hw i
  intro hmem
  apply hi
  rcases Finset.mem_union.mp hmem with hA | hS'
  · exact Finset.mem_union_left T hA
  · exact Finset.mem_union_right A (Finset.mem_union_left R hS')

end Definitions

section WalkFactorizationHelpers

variable {V : Type*}

/-- Concatenate a prefix trajectory `w₁` of length `t₁` and a suffix trajectory `w₂` of length `t₂`
(using `w₁` on indices `0..t₁` and `w₂` shifted by `t₁` on indices `(t₁ + 1)..(t₁ + t₂)`). -/
private def walkConcat {t₁ t₂ : ℕ} (w₁ : Fin (t₁ + 1) → V) (w₂ : Fin (t₂ + 1) → V) :
    Fin (t₁ + t₂ + 1) → V :=
  fun i => if h : i.1 ≤ t₁ then w₁ ⟨i.1, by omega⟩ else w₂ ⟨i.1 - t₁, by omega⟩

private lemma walkConcat_of_le {t₁ t₂ : ℕ} (w₁ : Fin (t₁ + 1) → V) (w₂ : Fin (t₂ + 1) → V)
    (i : Fin (t₁ + t₂ + 1)) (hi : i.1 ≤ t₁) :
    walkConcat w₁ w₂ i = w₁ ⟨i.1, by omega⟩ := by
  simp [walkConcat, hi]

private lemma walkConcat_of_gt {t₁ t₂ : ℕ} (w₁ : Fin (t₁ + 1) → V) (w₂ : Fin (t₂ + 1) → V)
    (i : Fin (t₁ + t₂ + 1)) (hi : t₁ < i.1) :
    walkConcat w₁ w₂ i = w₂ ⟨i.1 - t₁, by omega⟩ := by
  have hnot : ¬ i.1 ≤ t₁ := by omega
  simp [walkConcat, hnot]

private lemma walkWeight_walkConcat [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) {t₁ t₂ : ℕ} (w₁ : Fin (t₁ + 1) → V) (w₂ : Fin (t₂ + 1) → V)
    (hmatch : w₂ 0 = w₁ (Fin.last t₁)) :
    walkWeight G v₀ (walkConcat w₁ w₂) =
      walkWeight G v₀ w₁ * walkWeight G (w₁ (Fin.last t₁)) w₂ := by
  rw [walkWeight_def, walkWeight_def, walkWeight_def]
  have h0 : walkConcat w₁ w₂ 0 = w₁ 0 := walkConcat_of_le w₁ w₂ 0 (Nat.zero_le t₁)
  rw [h0, ite_eq_left_iff.mpr (fun h => absurd hmatch h), one_mul, mul_assoc]
  congr 1
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : walkConcat w₁ w₂ (Fin.castAdd t₂ i).castSucc = w₁ i.castSucc := by
      rw [walkConcat_of_le w₁ w₂ _ (by simp)]
      rfl
    have h2 : walkConcat w₁ w₂ (Fin.castAdd t₂ i).succ = w₁ i.succ := by
      rw [walkConcat_of_le w₁ w₂ _ (by simp)]
      rfl
    rw [h1, h2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : walkConcat w₁ w₂ (Fin.natAdd t₁ j).castSucc = w₂ j.castSucc := by
      by_cases hj : j.1 = 0
      · rw [walkConcat_of_le w₁ w₂ _ (by simp [hj])]
        have hj0 : j.castSucc = 0 := Fin.ext hj
        have hlast : (⟨(Fin.natAdd t₁ j).castSucc.1, by simp [hj]⟩ : Fin (t₁ + 1)) =
            Fin.last t₁ := Fin.ext (by simp [hj])
        rw [hlast, hj0, hmatch]
      · rw [walkConcat_of_gt w₁ w₂ _ (by simp; omega)]
        congr 1
        ext
        simp
    have h2 : walkConcat w₁ w₂ (Fin.natAdd t₁ j).succ = w₂ j.succ := by
      rw [walkConcat_of_gt w₁ w₂ _ (by simp)]
      congr 1
      ext
      simp
      omega
    rw [h1, h2]

private lemma rwProb_congr_start [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (t : ℕ) {P Q : (Fin (t + 1) → V) → Prop}
    (h : ∀ w : Fin (t + 1) → V, w 0 = u → (P w ↔ Q w)) :
    rwProb G u t P = rwProb G u t Q := by
  classical
  rw [rwProb_def, rwProb_def]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw0 : w 0 = u
  · simp [h w hw0]
  · have hzero : walkWeight G u w = 0 := by rw [walkWeight_def]; simp [hw0]
    simp [hzero]

private lemma rwProb_split [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t₁ t₂ : ℕ) (P : (Fin (t₁ + t₂ + 1) → V) → Prop) :
    rwProb G v₀ (t₁ + t₂) P =
      ∑ w₁ : Fin (t₁ + 1) → V,
        walkWeight G v₀ w₁ *
          rwProb G (w₁ (Fin.last t₁)) t₂ (fun w₂ => P (walkConcat w₁ w₂)) := by
  classical
  let e : (Fin (t₁ + 1) → V) × (Fin t₂ → V) ≃ (Fin (t₁ + t₂ + 1) → V) :=
    { toFun := fun p => walkConcat p.1 (Fin.cons (p.1 (Fin.last t₁)) p.2)
      invFun := fun w =>
        (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨t₁ + 1 + j.1, by omega⟩)
      left_inv := fun ⟨w₁, tail⟩ => by
        refine Prod.ext ?_ ?_
        · ext i
          dsimp only
          have hi : i.1 ≤ t₁ := by omega
          exact walkConcat_of_le w₁ _ ⟨i.1, by omega⟩ hi
        · ext j
          dsimp only
          have hj : t₁ < t₁ + 1 + j.1 := by omega
          rw [walkConcat_of_gt w₁ _ ⟨t₁ + 1 + j.1, by omega⟩ hj]
          have heq : (⟨t₁ + 1 + j.1 - t₁, by omega⟩ : Fin (t₂ + 1)) = j.succ :=
            Fin.ext (by simp; omega)
          rw [heq, Fin.cons_succ]
      right_inv := fun w => by
        ext i
        dsimp only
        by_cases hi : i.1 ≤ t₁
        · exact walkConcat_of_le _ _ i hi
        · rw [walkConcat_of_gt _ _ i (by omega)]
          let j : Fin t₂ := ⟨i.1 - t₁ - 1, by omega⟩
          have heq : (⟨i.1 - t₁, by omega⟩ : Fin (t₂ + 1)) = j.succ :=
            Fin.ext (by dsimp [j]; omega)
          rw [heq, Fin.cons_succ]
          congr 1
          ext
          dsimp [j]
          omega }
  rw [rwProb_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [rwProb_def, Finset.mul_sum]
  let e2 : V × (Fin t₂ → V) ≃ (Fin (t₂ + 1) → V) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w₂ => (w₂ 0, Fin.tail w₂)
      left_inv := fun ⟨x, tail⟩ => by
        refine Prod.ext (by simp) ?_
        ext j
        simp [Fin.tail]
      right_inv := fun w₂ => Fin.cons_self_tail w₂ }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (w₁ (Fin.last t₁))]
  · refine Finset.sum_congr rfl fun tail _ => ?_
    have hmatch : Fin.cons (α := fun _ => V) (w₁ (Fin.last t₁)) tail 0 = w₁ (Fin.last t₁) :=
      Fin.cons_zero _ _
    dsimp [e, e2]
    split_ifs
    · exact walkWeight_walkConcat G v₀ w₁ _ hmatch
    · ring
  · intro x _ hx
    refine Finset.sum_eq_zero fun tail _ => ?_
    dsimp [e2]
    have h0 : walkWeight G (w₁ (Fin.last t₁)) (Fin.cons x tail) = 0 := by
      rw [walkWeight_def, Fin.cons_zero]
      simp [hx]
    simp [h0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma rwProb_prefix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) (v₀ : V) (t₁ t₂ : ℕ) (Q : (Fin (t₁ + 1) → V) → Prop) :
    rwProb G v₀ (t₁ + t₂) (fun w => Q (fun i : Fin (t₁ + 1) => w ⟨i.1, by omega⟩)) =
      rwProb G v₀ t₁ Q := by
  classical
  rw [rwProb_split G v₀ t₁ t₂, rwProb_def]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  have hpre : ∀ w₂ : Fin (t₂ + 1) → V,
      (fun i : Fin (t₁ + 1) => walkConcat w₁ w₂ ⟨i.1, by omega⟩) = w₁ := fun w₂ => by
    ext i
    have hi : i.1 ≤ t₁ := by omega
    exact walkConcat_of_le w₁ w₂ ⟨i.1, by omega⟩ hi
  simp_rw [hpre]
  by_cases hQ : Q w₁
  · simp only [hQ, ↓reduceIte]
    rw [rwProb_true G hd, mul_one]
  · simp only [hQ, ↓reduceIte]
    rw [rwProb_def]
    simp

private lemma rwProb_split_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (t₁ t₂ : ℕ)
    (P₁ : (Fin (t₁ + 1) → V) → Prop)
    (P₂ : (Fin (t₁ + 1) → V) → (Fin (t₂ + 1) → V) → Prop)
    (P : (Fin (t₁ + t₂ + 1) → V) → Prop)
    {c : ℝ}
    (himp : ∀ w₁ w₂, P₁ w₁ → w₂ 0 = w₁ (Fin.last t₁) → P₂ w₁ w₂ → P (walkConcat w₁ w₂))
    (hc : ∀ w₁, P₁ w₁ → c ≤ rwProb G (w₁ (Fin.last t₁)) t₂ (P₂ w₁)) :
    rwProb G v₀ t₁ P₁ * c ≤ rwProb G v₀ (t₁ + t₂) P := by
  classical
  rw [rwProb_split G v₀ t₁ t₂, rwProb_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun w₁ _ => ?_
  split_ifs with h1
  · refine mul_le_mul_of_nonneg_left ?_ (walkWeight_nonneg G v₀ w₁)
    refine (hc w₁ h1).trans ?_
    rw [← rwProb_congr_start G (w₁ (Fin.last t₁)) t₂
      (P := fun w₂ => w₂ 0 = w₁ (Fin.last t₁) ∧ P₂ w₁ w₂) (Q := P₂ w₁)
      (fun w₂ hw2 => by simp [hw2])]
    exact rwProb_mono G (w₁ (Fin.last t₁)) t₂ fun w₂ ⟨hw2, h2⟩ => himp w₁ w₂ h1 hw2 h2
  · rw [zero_mul]
    exact mul_nonneg (walkWeight_nonneg G v₀ w₁) (rwProb_nonneg G _ _ _)

private lemma rwProb_coord_eq_pow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (v₀ u : V) {k m : ℕ} (hm : m ≤ k) :
    rwProb G v₀ k (fun w => w ⟨m, by omega⟩ = u) = ((walkMatrix G) ^ m) v₀ u := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := rwProb_prefix G hd v₀ m r (fun w => w (Fin.last m) = u)
  rw [rwProb_last_eq_pow] at h
  exact h

private lemma rwProb_and_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (v₀ : V) (t : ℕ)
    (P Q : (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t P + rwProb G v₀ t Q - 1 ≤ rwProb G v₀ t (fun w => P w ∧ Q w) := by
  have h1 : rwProb G v₀ t (fun w => ¬ (P w ∧ Q w)) ≤
      rwProb G v₀ t (fun w => ¬ P w) + rwProb G v₀ t (fun w => ¬ Q w) := by
    refine (rwProb_mono G v₀ t fun w hw => ?_).trans (rwProb_or_le G v₀ t _ _)
    exact not_and_or.mp hw
  rw [rwProb_compl G hd, rwProb_compl G hd, rwProb_compl G hd] at h1
  linarith

private lemma rwProb_and3_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (v₀ : V) (t : ℕ)
    (P Q R : (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t P + rwProb G v₀ t Q + rwProb G v₀ t R - 2 ≤
      rwProb G v₀ t (fun w => P w ∧ Q w ∧ R w) := by
  have h1 := rwProb_and_lower G hd v₀ t P (fun w => Q w ∧ R w)
  have h2 := rwProb_and_lower G hd v₀ t Q R
  linarith

private lemma walkMatrix_pow_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (v u : V) :
    0 ≤ ((walkMatrix G) ^ t) v u := by
  rw [← rwProb_last_eq_pow]
  exact rwProb_nonneg G v t _

private lemma walkMatrix_pow_reversible [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (t : ℕ) (v u : V) :
    (G.degree v : ℝ) * ((walkMatrix G) ^ t) v u =
      (G.degree u : ℝ) * ((walkMatrix G) ^ t) u v := by
  induction t generalizing v u with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : v = u
    · subst h; rfl
    · have h' : u ≠ v := Ne.symm h
      simp [h, h']
  | succ t ih =>
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hstep : (G.degree v : ℝ) * walkMatrix G v y = (G.degree y : ℝ) * walkMatrix G y v := by
      rw [walkMatrix_apply, walkMatrix_apply]
      by_cases hadj : G.Adj v y
      · have hadj' : G.Adj y v := G.adj_symm hadj
        simp only [hadj, hadj', ↓reduceIte]
        have hdv : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd v).ne'
        have hdy : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd y).ne'
        field_simp [hdv, hdy]
      · have hadj' : ¬ G.Adj y v := fun h => hadj (G.adj_symm h)
        simp [hadj, hadj']
    calc (G.degree v : ℝ) * (walkMatrix G v y * ((walkMatrix G) ^ t) y u)
        = ((G.degree v : ℝ) * walkMatrix G v y) * ((walkMatrix G) ^ t) y u := by ring
      _ = ((G.degree y : ℝ) * walkMatrix G y v) * ((walkMatrix G) ^ t) y u := by rw [hstep]
      _ = walkMatrix G y v * ((G.degree y : ℝ) * ((walkMatrix G) ^ t) y u) := by ring
      _ = walkMatrix G y v * ((G.degree u : ℝ) * ((walkMatrix G) ^ t) u y) := by rw [ih y u]
      _ = (G.degree u : ℝ) * (((walkMatrix G) ^ t) u y * walkMatrix G y v) := by ring

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnn : 0 ≤ 1 - x := by linarith
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 : Real.exp (-2 * x) * ((1 - x) * Real.exp (2 * x)) = 1 - x := by
    rw [mul_left_comm, ← Real.exp_add]
    have hzero : -2 * x + 2 * x = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-2 * x)).le
  linarith

private lemma rwProb_one_step_avoid [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (u : V) (F : Finset V) :
    1 - (F.card : ℝ) / (G.degree u : ℝ) ≤
      rwProb G u 1 (fun w => w 1 ∉ F) := by
  have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
  have hprob : rwProb G u 1 (fun w => w 1 ∉ F) =
      ((G.neighborFinset u \ F).card : ℝ) / (G.degree u : ℝ) := by
    have hlast : (fun w : Fin 2 → V => w 1 ∉ F) =
        fun w => w (Fin.last 1) ∈ (Finset.univ \ F) := by
      ext w
      simp [Fin.last]
    rw [hlast, rwProb_last_mem_eq_sum_pow]
    simp only [pow_one, walkMatrix_apply]
    have hsum : (∑ x ∈ Finset.univ \ F,
        if G.Adj u x then (1 : ℝ) / (G.degree u : ℝ) else 0) =
        ∑ _x ∈ G.neighborFinset u \ F, (1 : ℝ) / (G.degree u : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hprob]
  have hcard : G.degree u ≤ (G.neighborFinset u \ F).card + F.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u \ F) ∪ F := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact Finset.mem_union_right _ hxF
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (G.degree u : ℝ) - (F.card : ℝ) ≤ ((G.neighborFinset u \ F).card : ℝ) := by
    have hR : (G.degree u : ℝ) ≤ ((G.neighborFinset u \ F).card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [sub_le_iff_le_add]
  have h1 : (G.degree u : ℝ) / (G.degree u : ℝ) = 1 := div_self hdu_pos.ne'
  rw [← h1, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hdu_pos.le

private lemma rwProb_selfAvoiding_avoid_pow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (S : Finset V) (v : V) (m : ℕ)
    {B : ℝ} (hBm : ∀ j < m, (S.card : ℝ) + (j : ℝ) + 1 ≤ B)
    (hBδ : B ≤ (G.minDegree : ℝ)) :
    (1 - B / (G.minDegree : ℝ)) ^ m ≤
      rwProb G v m (fun w => IsSelfAvoiding w ∧ avoidsInFirstSteps m S w) := by
  have hne : Nonempty V := ⟨v⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    rw [hv₀]
    exact Nat.cast_pos.mpr (hd v₀)
  induction m with
  | zero =>
    rw [pow_zero]
    have htriv : (fun w : Fin 1 → V => IsSelfAvoiding w ∧ avoidsInFirstSteps 0 S w) =
        fun _ => True := by
      ext w
      simp only [iff_true, isSelfAvoiding_iff, avoidsInFirstSteps_iff]
      exact ⟨Function.injective_of_subsingleton w, fun i => Fin.elim0 i⟩
    rw [htriv, rwProb_true G hd]
  | succ m ih =>
    have hBm_prev : ∀ j < m, (S.card : ℝ) + (j : ℝ) + 1 ≤ B :=
      fun j hj => hBm j (Nat.lt_succ_of_lt hj)
    have hih := ih hBm_prev
    rw [pow_succ]
    have hfactor :
        rwProb G v m (fun w => IsSelfAvoiding w ∧ avoidsInFirstSteps m S w) *
          (1 - B / (G.minDegree : ℝ)) ≤
          rwProb G v (m + 1) (fun w => IsSelfAvoiding w ∧ avoidsInFirstSteps (m + 1) S w) := by
      refine rwProb_split_lower G v m 1
        (fun w₁ => IsSelfAvoiding w₁ ∧ avoidsInFirstSteps m S w₁)
        (fun w₁ w₂ => w₂ 1 ∉ S ∪ Finset.univ.image w₁)
        (fun w => IsSelfAvoiding w ∧ avoidsInFirstSteps (m + 1) S w)
        ?_ ?_
      · intro w₁ w₂ ⟨hsa1, hav1⟩ _ hnot
        have hnotS : w₂ 1 ∉ S := fun h => hnot (Finset.mem_union_left _ h)
        have hnotImg : ∀ a : Fin (m + 1), w₁ a ≠ w₂ 1 := fun a ha =>
          hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩))
        refine ⟨?_, ?_⟩
        · rw [isSelfAvoiding_iff] at hsa1 ⊢
          intro a b hab
          by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
          · rw [walkConcat_of_le w₁ w₂ a ha, walkConcat_of_le w₁ w₂ b hb] at hab
            have heq := hsa1 hab
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · rw [walkConcat_of_le w₁ w₂ a ha, walkConcat_of_gt w₁ w₂ b (by omega)] at hab
            have hb1 : (⟨b.1 - m, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
            rw [hb1] at hab
            exact absurd hab (hnotImg _)
          · rw [walkConcat_of_gt w₁ w₂ a (by omega), walkConcat_of_le w₁ w₂ b hb] at hab
            have ha1 : (⟨a.1 - m, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
            rw [ha1] at hab
            exact absurd hab.symm (hnotImg _)
          · exact Fin.ext (by omega)
        · rw [avoidsInFirstSteps_iff] at hav1 ⊢
          intro i
          by_cases hi : i.succ.1 ≤ m
          · rw [walkConcat_of_le w₁ w₂ i.succ hi]
            let j : Fin m := ⟨i.1, by simp at hi; omega⟩
            have hj : (⟨i.succ.1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [j])
            rw [hj]
            exact hav1 j
          · rw [walkConcat_of_gt w₁ w₂ i.succ (by omega)]
            have hi_eq : i.1 = m := by
              have hlt : i.1 < m + 1 := i.isLt
              simp at hi
              omega
            have hi1 : (⟨i.succ.1 - m, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hi_eq])
            rw [hi1]
            exact hnotS
      · intro w₁ _
        let u := w₁ (Fin.last m)
        let F := S ∪ Finset.univ.image w₁
        have hFcard : (F.card : ℝ) ≤ B := by
          have h1 : F.card ≤ S.card + (Finset.univ.image w₁).card := Finset.card_union_le _ _
          have h2 : (Finset.univ.image w₁).card ≤ m + 1 := by
            refine (Finset.card_image_le).trans ?_
            simp
          have h3 : (F.card : ℝ) ≤ (S.card : ℝ) + (m : ℝ) + 1 := by
            have : F.card ≤ S.card + m + 1 := by omega
            exact_mod_cast this
          exact h3.trans (hBm m (Nat.lt_succ_self m))
        have hdu_ge : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by
          exact_mod_cast G.minDegree_le_degree u
        have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
        have hdiv : (F.card : ℝ) / (G.degree u : ℝ) ≤ B / (G.minDegree : ℝ) := by
          calc (F.card : ℝ) / (G.degree u : ℝ)
              ≤ B / (G.degree u : ℝ) := div_le_div_of_nonneg_right hFcard hdu_pos.le
            _ ≤ B / (G.minDegree : ℝ) := by
                have hB_nn : 0 ≤ B := by
                  have := hBm m (Nat.lt_succ_self m)
                  linarith [Nat.cast_nonneg (α := ℝ) S.card, Nat.cast_nonneg (α := ℝ) m]
                exact div_le_div_of_nonneg_left hB_nn hδ_pos hdu_ge
        exact (by linarith : 1 - B / (G.minDegree : ℝ) ≤ 1 - (F.card : ℝ) / (G.degree u : ℝ)).trans
          (rwProb_one_step_avoid G hd u F)
    have hnn : 0 ≤ 1 - B / (G.minDegree : ℝ) := by
      have : B / (G.minDegree : ℝ) ≤ 1 := (div_le_one hδ_pos).mpr hBδ
      linarith
    exact (mul_le_mul_of_nonneg_right hih hnn).trans hfactor

end WalkFactorizationHelpers

section Section34Results

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Claim 3.8**: in a `100`-almost-regular graph without isolated vertices, for every `A ⊆ V`
and `β > 0`, the number of vertices `v` whose length-`k` random walk hits `A` with probability
at least `β` is at most `100 k |A| / β`. -/
theorem claim_bad_set (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {β : ℝ} (hβ : 0 < β)
    (hd : ∀ v : V, 0 < G.degree v) (hreg : IsKAlmostRegular G 100) (A : Finset V) :
    (((by classical exact Finset.univ.filter (fun v : V =>
        β ≤ rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w))) : Finset V).card : ℝ) ≤
      100 * (k : ℝ) * (A.card : ℝ) / β := by
  classical
  let B := Finset.univ.filter (fun v : V =>
    β ≤ rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w))
  have hrev_le : ∀ (t : ℕ) (v u : V),
      ((walkMatrix G) ^ t) v u ≤ 100 * ((walkMatrix G) ^ t) u v := fun t v u => by
    have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
    have hdeg := hreg.degree_le_mul_degree (by norm_num) u v
    have hnn := walkMatrix_pow_nonneg G t u v
    have hmul : (G.degree v : ℝ) * ((walkMatrix G) ^ t) v u ≤
        (G.degree v : ℝ) * (100 * ((walkMatrix G) ^ t) u v) := by
      rw [walkMatrix_pow_reversible G hd t v u]
      have := mul_le_mul_of_nonneg_right hdeg hnn
      linarith
    exact le_of_mul_le_mul_left hmul hdv_pos
  have hpt : ∀ v : V, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) ≤
      ∑ i : Fin k, ∑ a ∈ A, ((walkMatrix G) ^ (i.1 + 1)) v a := fun v => by
    have hrewrite : (fun w : Fin (k + 1) → V => ¬ avoidsInFirstSteps k A w) =
        fun w => ∃ i ∈ (Finset.univ : Finset (Fin k)), w i.succ ∈ A := by
      ext w
      simp [avoidsInFirstSteps_iff]
    rw [hrewrite]
    refine (rwProb_exists_le_sum G v k Finset.univ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have hmem : (fun w : Fin (k + 1) → V => w i.succ ∈ A) =
        fun w => ∃ a ∈ A, w ⟨i.1 + 1, by omega⟩ = a := by
      ext w
      constructor
      · intro h; exact ⟨w i.succ, h, rfl⟩
      · rintro ⟨a, ha, hwa⟩; exact hwa ▸ ha
    rw [hmem]
    refine (rwProb_exists_le_sum G v k A _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [rwProb_coord_eq_pow G hd v a (by omega : i.1 + 1 ≤ k)]
  have hsum_ub : ∑ v : V, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) ≤
      100 * (k : ℝ) * (A.card : ℝ) := by
    calc ∑ v : V, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w)
        ≤ ∑ v : V, ∑ i : Fin k, ∑ a ∈ A, ((walkMatrix G) ^ (i.1 + 1)) v a :=
          Finset.sum_le_sum fun v _ => hpt v
      _ = ∑ i : Fin k, ∑ v : V, ∑ a ∈ A, ((walkMatrix G) ^ (i.1 + 1)) v a := Finset.sum_comm
      _ = ∑ i : Fin k, ∑ a ∈ A, ∑ v : V, ((walkMatrix G) ^ (i.1 + 1)) v a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i : Fin k, ∑ a ∈ A, ∑ v : V, 100 * ((walkMatrix G) ^ (i.1 + 1)) a v := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun v _ => hrev_le (i.1 + 1) v a
      _ = ∑ _i : Fin k, ∑ _a ∈ A, (100 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, walkMatrix_pow_row_sum G hd, mul_one]
      _ = 100 * (k : ℝ) * (A.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hsum_lb : β * (B.card : ℝ) ≤
      ∑ v : V, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) := by
    calc β * (B.card : ℝ)
        = ∑ _v ∈ B, β := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ B, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) :=
          Finset.sum_le_univ_sum_of_nonneg fun v => rwProb_nonneg G v k _
  rw [le_div_iff₀ hβ]
  linarith

/-- Strengthened **Claim 3.9**: in a `100`-almost-regular graph with `2 k ≤ δ(G)`, a length-`k`
random walk starting at `v` is fully self-avoiding (including distinct from `v`) and avoids a
set `S` of size at most `k` with probability at least `1 - 200 k² / Δ(G)`. -/
theorem claim_selfavoidingkwalk_isSelfAvoiding (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hd : ∀ v : V, 0 < G.degree v) (hreg : IsKAlmostRegular G 100)
    (hdk : 2 * k ≤ G.minDegree) (S : Finset V) (hS : S.card ≤ k) (v : V) :
    1 - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
      rwProb G v k (fun w => IsSelfAvoiding w ∧ avoidsInFirstSteps k S w) := by
  have hne : Nonempty V := ⟨v⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    rw [hv₀]
    exact Nat.cast_pos.mpr (hd v₀)
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (hd v)) (by exact_mod_cast G.degree_le_maxDegree v)
  have hBδ : (2 * (k : ℝ)) ≤ (G.minDegree : ℝ) := by exact_mod_cast hdk
  have hBm : ∀ j < k, (S.card : ℝ) + (j : ℝ) + 1 ≤ 2 * (k : ℝ) := fun j hj => by
    have : S.card + j + 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hpow := rwProb_selfAvoiding_avoid_pow G hd S v k hBm hBδ
  have hbern : 1 - (k : ℝ) * (2 * (k : ℝ) / (G.minDegree : ℝ)) ≤
      (1 - 2 * (k : ℝ) / (G.minDegree : ℝ)) ^ k :=
    one_sub_mul_le_pow_real ((div_le_one hδ_pos).mpr hBδ) k
  have hreg' : (G.maxDegree : ℝ) ≤ 100 * (G.minDegree : ℝ) := (isKAlmostRegular_iff G 100).mp hreg
  have hratio : (k : ℝ) * (2 * (k : ℝ) / (G.minDegree : ℝ)) ≤
      200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) := by
    have hlhs : (k : ℝ) * (2 * (k : ℝ) / (G.minDegree : ℝ)) =
        2 * (k : ℝ) ^ 2 / (G.minDegree : ℝ) := by ring
    rw [hlhs, div_le_div_iff₀ hδ_pos hΔ_pos]
    have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- **Claim 3.9**: in a `100`-almost-regular graph with `2 k ≤ δ(G)`, for any `S ⊆ V` with
`|S| ≤ k` and any `v ∈ V`, a length-`k` random walk starting at `v` has pairwise distinct steps
`X_1^v, ..., X_k^v` all outside `S` with probability at least `1 - 200 k² / Δ(G)`. -/
theorem claim_selfavoidingkwalk (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hd : ∀ v : V, 0 < G.degree v) (hreg : IsKAlmostRegular G 100)
    (hdk : 2 * k ≤ G.minDegree)
    (S : Finset V) (hS : S.card ≤ k) (v : V) :
    1 - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
      rwProb G v k (fun w =>
        (∀ i j : Fin k, i < j → w i.succ ≠ w j.succ) ∧ avoidsInFirstSteps k S w) := by
  refine (claim_selfavoidingkwalk_isSelfAvoiding G hd hreg hdk S hS v).trans ?_
  refine rwProb_mono G v k fun w ⟨hsa, hav⟩ => ⟨?_, hav⟩
  intro i j hij hEq
  rw [isSelfAvoiding_iff] at hsa
  have hsucc : i.succ = j.succ := hsa hEq
  have : i.1 = j.1 := by
    have := congrArg Fin.val hsucc
    simpa using this
  exact ne_of_lt hij (Fin.ext this)

/-- **Lemma 3.10**: for any `A ⊆ V` with `|A| ≤ β² n / (10⁶ k)`, the set `good` of vertices `v`
with `α_v(A) ≥ 1 - β - 200 k² / Δ(G)` has size at least `n - 100 k |A| / β`, and every length-`k`
random walk lands in `good` with probability at least `1 - 10⁵ k |A| / (β n) ≥ 1 - β / 10`. -/
theorem lemma_good_set (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} {k : ℕ}
    (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G X Y k)
    (hdk : 2 * k ≤ G.minDegree)
    (A : Finset V)
    (hA : (A.card : ℝ) ≤ sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) :
    let good : Finset V := by
      classical
      exact Finset.univ.filter (fun v : V =>
        1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤ alphaAvoid G k v A)
    (Fintype.card V : ℝ) - 100 * (k : ℝ) * (A.card : ℝ) / sawBeta ≤ (good.card : ℝ) ∧
    ∀ v : V,
      1 - 10 ^ 5 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) ≤
        rwProb G v k (fun w => w (Fin.last k) ∈ good) ∧
      1 - sawBeta / 10 ≤ rwProb G v k (fun w => w (Fin.last k) ∈ good) := by
  classical
  intro good
  have hd : ∀ v : V, 0 < G.degree v := ((hasMixingTime_def G X Y k) ▸ hmix).2.2.2.1
  by_cases hne : Nonempty V
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk_le_n : k ≤ Fintype.card V := by
      obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
      have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
      omega
    have halpha_lb : ∀ v : V,
        rwProb G v k (avoidsInFirstSteps k A) - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
          alphaAvoid G k v A := fun v => by
      rw [alphaAvoid_def]
      obtain ⟨S₀, _, hS₀card⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset V).card by simpa using hk_le_n)
      refine le_csInf ⟨_, S₀, hS₀card, rfl⟩ ?_
      rintro _ ⟨S, hScard, rfl⟩
      have hS_le : S.card ≤ k := le_of_eq hScard
      have hcl := claim_selfavoidingkwalk G hd hreg hdk S hS_le v
      have hSprob : 1 - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
          rwProb G v k (avoidsInFirstSteps k S) :=
        hcl.trans (rwProb_mono G v k fun _ hw => hw.2)
      have hunion : rwProb G v k (fun w => ¬ avoidsInFirstSteps k (A ∪ S) w) ≤
          rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w) +
            rwProb G v k (fun w => ¬ avoidsInFirstSteps k S w) := by
        refine (rwProb_mono G v k fun w hw => ?_).trans (rwProb_or_le G v k _ _)
        simp only [avoidsInFirstSteps_iff, not_forall, Classical.not_not] at hw ⊢
        obtain ⟨i, hi⟩ := hw
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact Or.inl ⟨i, h1⟩
        · exact Or.inr ⟨i, h2⟩
      rw [rwProb_compl G hd, rwProb_compl G hd, rwProb_compl G hd] at hunion
      linarith
    let bad := Finset.univ.filter (fun v : V =>
      sawBeta ≤ rwProb G v k (fun w => ¬ avoidsInFirstSteps k A w))
    have hcompl_sub : goodᶜ ⊆ bad := by
      intro v hv
      simp only [good, bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hv ⊢
      have hlb := halpha_lb v
      rw [rwProb_compl G hd]
      linarith
    have hcompl_card : (goodᶜ.card : ℝ) ≤ 100 * (k : ℝ) * (A.card : ℝ) / sawBeta := by
      have h1 : (goodᶜ.card : ℝ) ≤ (bad.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcompl_sub
      exact h1.trans (claim_bad_set G k sawBeta_pos hd hreg A)
    have hsum_card : (good.card : ℝ) + (goodᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl good
    refine ⟨by linarith, fun v => ?_⟩
    have hmix_bad : rwProb G v k (fun w => w (Fin.last k) ∈ goodᶜ) ≤
        10 ^ 5 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) := by
      have h1 := mixing_time_set_upper G (by norm_num : (1 : ℝ) ≤ 100) hreg hmix le_rfl v goodᶜ
      have h2 : (4 * (100 : ℝ) / (Fintype.card V : ℝ)) * (goodᶜ.card : ℝ) ≤
          (4 * (100 : ℝ) / (Fintype.card V : ℝ)) * (100 * (k : ℝ) * (A.card : ℝ) / sawBeta) :=
        mul_le_mul_of_nonneg_left hcompl_card (by positivity)
      have h3 : (4 * (100 : ℝ) / (Fintype.card V : ℝ)) *
            (100 * (k : ℝ) * (A.card : ℝ) / sawBeta) =
          4 * 10 ^ 4 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) := by
        ring
      have h4 : 4 * 10 ^ 4 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) ≤
          10 ^ 5 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) := by
        have hβn : 0 < sawBeta * (Fintype.card V : ℝ) := mul_pos sawBeta_pos hn_pos
        refine div_le_div_of_nonneg_right ?_ hβn.le
        have hnn : 0 ≤ (k : ℝ) * (A.card : ℝ) := by positivity
        linarith
      exact h1.trans (h2.trans (h3 ▸ h4))
    have hcompl_prob : rwProb G v k (fun w => w (Fin.last k) ∈ goodᶜ) =
        1 - rwProb G v k (fun w => w (Fin.last k) ∈ good) := by
      have heq : (fun w : Fin (k + 1) → V => w (Fin.last k) ∈ goodᶜ) =
          fun w => ¬ (w (Fin.last k) ∈ good) := by
        ext w; simp
      rw [heq, rwProb_compl G hd]
    have hfirst : 1 - 10 ^ 5 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) ≤
        rwProb G v k (fun w => w (Fin.last k) ∈ good) := by
      linarith
    have hsecond_bound : 10 ^ 5 * (k : ℝ) * (A.card : ℝ) / (sawBeta * (Fintype.card V : ℝ)) ≤
        sawBeta / 10 := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
        have := sawBeta_pos
        linarith
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hβn : 0 < sawBeta * (Fintype.card V : ℝ) := mul_pos sawBeta_pos hn_pos
        have hAk : (k : ℝ) * (A.card : ℝ) ≤ sawBeta ^ 2 * (Fintype.card V : ℝ) / 10 ^ 6 := by
          have h1 := mul_le_mul_of_nonneg_left hA hk_pos.le
          have h2 : (k : ℝ) * (sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) =
              sawBeta ^ 2 * (Fintype.card V : ℝ) / 10 ^ 6 := by
            field_simp [hk_pos.ne']
          linarith
        rw [div_le_div_iff₀ hβn (by norm_num : (0 : ℝ) < 10)]
        have h1 : 10 ^ 5 * ((k : ℝ) * (A.card : ℝ)) * 10 ≤
            10 ^ 5 * (sawBeta ^ 2 * (Fintype.card V : ℝ) / 10 ^ 6) * 10 := by
          nlinarith
        have h2 : 10 ^ 5 * (sawBeta ^ 2 * (Fintype.card V : ℝ) / 10 ^ 6) * 10 =
            sawBeta * (sawBeta * (Fintype.card V : ℝ)) := by ring
        linarith
    exact ⟨hfirst, by linarith⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hA0 : A.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim A ∅)
    have hgood0 : good.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim good ∅)
    refine ⟨?_, fun v => isEmptyElim v⟩
    simp [hA0, hgood0]

/-- Vertices visited in the first `k * j` steps of a length-`k * i` walk trajectory. -/
private def visitedPrefix (k j i : ℕ) (hj : j ≤ i) (w : Fin (k * i + 1) → V) : Finset V :=
  Finset.univ.image fun m : Fin (k * j + 1) =>
    w ⟨m.1, by have := Nat.mul_le_mul_left k hj; omega⟩

/-- Inductive invariant for Theorem 3.7 after `i` blocks of length `k`: the walk is
self-avoiding and (for `i ≥ 1`) its endpoint belongs to the good set `Z_i` for the vertices
visited in the first `i - 1` blocks. -/
private def goodAt (G : SimpleGraph V) [DecidableRel G.Adj] (k i : ℕ)
    (w : Fin (k * i + 1) → V) : Prop :=
  IsSelfAvoiding w ∧
    (i = 0 ∨
      1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
        alphaAvoid G k (w (Fin.last (k * i)))
          (visitedPrefix k (i - 1) i (Nat.sub_le i 1) w))

/-- **Theorem 3.7**: in a `100`-almost-regular graph with mixing time `k ≥ 1` and
`δ(G) ≥ 10³ k² / β` (where `β = 10⁻²⁸`), a random walk starting at any vertex `v` of length
`ℓ ≤ β² n / (10⁶ k)` is self-avoiding with probability at least `exp(-β³ n / (10⁵ k²))`. -/
theorem thm_self_avoiding (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} {k ℓ : ℕ}
    (hk : 1 ≤ k) (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G X Y k)
    (hd : 10 ^ 3 * (k : ℝ) ^ 2 / sawBeta ≤ (G.minDegree : ℝ))
    (hℓ : (ℓ : ℝ) ≤ sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ)))
    (v : V) :
    Real.exp (-(sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2))) ≤
      rwProb G v ℓ IsSelfAvoiding := by
  classical
  have hd_pos : ∀ u : V, 0 < G.degree u := ((hasMixingTime_def G X Y k) ▸ hmix).2.2.2.1
  have hne : Nonempty V := ⟨v⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < sawBeta := sawBeta_pos
  have hβ_le : sawBeta ≤ 1 / 10 := by rw [sawBeta_def]; norm_num
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) :=
    lt_of_lt_of_le (by positivity) hd
  have hΔ_ge_δ : (G.minDegree : ℝ) ≤ (G.maxDegree : ℝ) := by
    have h1 : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have h2 : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    exact_mod_cast h1.trans h2
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := lt_of_lt_of_le hδ_pos hΔ_ge_δ
  have hd_mul : 10 ^ 3 * (k : ℝ) ^ 2 ≤ sawBeta * (G.minDegree : ℝ) := by
    have h := (div_le_iff₀ hβ_pos).mp hd
    linarith
  have hdk : 2 * k ≤ G.minDegree := by
    have h1 : 2 * (k : ℝ) ≤ 10 ^ 3 * (k : ℝ) ^ 2 / sawBeta := by
      rw [le_div_iff₀ hβ_pos]
      nlinarith
    exact_mod_cast h1.trans hd
  have h200 : 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤ sawBeta / 5 := by
    rw [div_le_iff₀ hΔ_pos]
    nlinarith
  by_cases hℓ1 : ℓ ≤ 1
  · have hexp_le_one :
        Real.exp (-(sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2))) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have : 0 ≤ sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2) := by positivity
        linarith)
    have hprob_one : rwProb G v ℓ IsSelfAvoiding = 1 := by
      interval_cases ℓ
      · have heq : (IsSelfAvoiding : (Fin 1 → V) → Prop) = fun _ => True := by
          ext w; simp [isSelfAvoiding_iff, Function.injective_of_subsingleton]
        rw [heq, rwProb_true G hd_pos]
      · rw [← rwProb_true G hd_pos v 1, rwProb_def, rwProb_def]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hsa : IsSelfAvoiding w
        · simp only [hsa, ↓reduceIte]
        · simp only [hsa, ↓reduceIte]
          rw [isSelfAvoiding_iff] at hsa
          have heq01 : w 0 = w 1 := by
            by_contra hne01
            apply hsa
            intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact absurd hab hne01
            · exact absurd hab.symm hne01
            · rfl
          have hwt0 : walkWeight G v w = 0 := by
            rw [walkWeight_def, Fin.prod_univ_one]
            have h0 : (0 : Fin 1).castSucc = 0 := rfl
            have h1 : (0 : Fin 1).succ = 1 := rfl
            rw [h0, h1, ← heq01, walkMatrix_apply]
            simp
          simp [hwt0]
    linarith
  · by_cases hℓk : ℓ ≤ k
    · have hBδ : (ℓ : ℝ) ≤ (G.minDegree : ℝ) := by
        have : ℓ ≤ G.minDegree := by omega
        exact_mod_cast this
      have hBm : ∀ j < ℓ, ((∅ : Finset V).card : ℝ) + (j : ℝ) + 1 ≤ (ℓ : ℝ) := fun j hj => by
        simp only [Finset.card_empty, Nat.cast_zero, zero_add]
        have : j + 1 ≤ ℓ := by omega
        exact_mod_cast this
      have hpow := rwProb_selfAvoiding_avoid_pow G hd_pos ∅ v ℓ hBm hBδ
      have hprob_ge : (1 - (ℓ : ℝ) / (G.minDegree : ℝ)) ^ ℓ ≤ rwProb G v ℓ IsSelfAvoiding :=
        hpow.trans (rwProb_mono G v ℓ fun _ hw => hw.1)
      have hbern : 1 - (ℓ : ℝ) * ((ℓ : ℝ) / (G.minDegree : ℝ)) ≤
          (1 - (ℓ : ℝ) / (G.minDegree : ℝ)) ^ ℓ :=
        one_sub_mul_le_pow_real ((div_le_one hδ_pos).mpr hBδ) ℓ
      let x : ℝ := (ℓ : ℝ) * sawBeta / (10 ^ 3 * (k : ℝ))
      have hℓkR : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hx_half : x ≤ 1 / 2 := by
        dsimp [x]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hstep_le : (ℓ : ℝ) * ((ℓ : ℝ) / (G.minDegree : ℝ)) ≤ x := by
        have h1 : (ℓ : ℝ) * ((ℓ : ℝ) / (G.minDegree : ℝ)) = (ℓ : ℝ) ^ 2 / (G.minDegree : ℝ) := by
          ring
        rw [h1]
        dsimp [x]
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have h3 : (ℓ : ℝ) ^ 2 * (10 ^ 3 * (k : ℝ)) ≤
            (ℓ : ℝ) * (10 ^ 3 * (k : ℝ) ^ 2) := by
          have : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * (k : ℝ) := by nlinarith
          nlinarith
        nlinarith
      have hexp_le : Real.exp (-(sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2))) ≤
          Real.exp (-2 * x) := by
        refine Real.exp_le_exp.mpr ?_
        have h2x : 2 * x ≤ sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2) := by
          dsimp [x]
          have h1 : 2 * ((ℓ : ℝ) * sawBeta / (10 ^ 3 * (k : ℝ))) ≤
              2 * ((sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) * sawBeta /
                (10 ^ 3 * (k : ℝ))) := by
            have hmul := mul_le_mul_of_nonneg_right hℓ hβ_pos.le
            have hdiv := div_le_div_of_nonneg_right hmul
              (by positivity : (0 : ℝ) ≤ 10 ^ 3 * (k : ℝ))
            linarith
          have h2 : 2 * ((sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) * sawBeta /
                (10 ^ 3 * (k : ℝ))) =
              2 * sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 9 * (k : ℝ) ^ 2) := by
            field_simp [hk_pos.ne']
          have h3 : 2 * sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 9 * (k : ℝ) ^ 2) ≤
              sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ sawBeta ^ 3 * (Fintype.card V : ℝ) * (k : ℝ) ^ 2 := by positivity
            linarith
          linarith
        linarith
      exact hexp_le.trans ((exp_neg_two_mul_le_one_sub hx0 hx_half).trans (by linarith))
    · have hk_lt_ℓ : k < ℓ := by omega
      let r : ℕ := (ℓ + k - 1) / k
      have hr_mul_le : r * k ≤ ℓ + k - 1 := Nat.div_mul_le_self (ℓ + k - 1) k
      have hℓ_le_rk : ℓ ≤ k * r := by
        have hlt : ℓ + k - 1 < (r + 1) * k := by
          have := Nat.lt_mul_div_succ (ℓ + k - 1) (by omega : 0 < k)
          simpa [r, Nat.mul_comm] using this
        have hmul : (r + 1) * k = k * r + k := by ring
        omega
      have hr_ge2 : 2 ≤ r := by
        have h1 : 2 * k ≤ ℓ + k - 1 := by omega
        have := Nat.div_le_div_right (c := k) h1
        rw [Nat.mul_div_cancel _ (by omega : 0 < k)] at this
        exact this
      have hk_le_n : k ≤ Fintype.card V := by
        obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
        have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
        omega
      have hind : ∀ i : ℕ, i ≤ r →
          (1 - 2 * sawBeta) ^ i ≤ rwProb G v (k * i) (goodAt G k i) := by
        intro i hi
        induction i with
        | zero =>
          rw [pow_zero]
          have htriv : goodAt G k 0 = fun _ => True := by
            ext w
            simp [goodAt, isSelfAvoiding_iff, Function.injective_of_subsingleton]
          rw [htriv, rwProb_true G hd_pos]
        | succ i ih =>
          have hih := ih (Nat.le_of_succ_le hi)
          rw [pow_succ]
          have hstep_prob :
              rwProb G v (k * i) (goodAt G k i) * (1 - 2 * sawBeta) ≤
                rwProb G v (k * (i + 1)) (goodAt G k (i + 1)) := by
            refine rwProb_split_lower G v (k * i) k
              (goodAt G k i)
              (fun w₁ w₂ =>
                let A := Finset.univ.image w₁
                let goodA := Finset.univ.filter (fun x : V =>
                  1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤ alphaAvoid G k x A)
                avoidsInFirstSteps k A w₂ ∧
                (∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ) ∧
                w₂ (Fin.last k) ∈ goodA)
              (goodAt G k (i + 1))
              ?_ ?_
            · intro w₁ w₂ ⟨hsa1, _⟩ _ ⟨havA, hdist, hgood⟩
              have hki : k * (i + 1) = k * i + k := by ring
              have hvis : visitedPrefix k (i + 1 - 1) (i + 1) (Nat.sub_le (i + 1) 1)
                    (walkConcat w₁ w₂) = Finset.univ.image w₁ := by
                change visitedPrefix k i (i + 1) (Nat.le_succ i) (walkConcat w₁ w₂) =
                  Finset.univ.image w₁
                ext x
                simp only [visitedPrefix, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨m, rfl⟩
                  have hm : m.1 ≤ k * i := by omega
                  exact ⟨m, (walkConcat_of_le w₁ w₂ ⟨m.1, by omega⟩ hm).symm⟩
                · rintro ⟨m, rfl⟩
                  have hm : m.1 ≤ k * i := by omega
                  exact ⟨m, walkConcat_of_le w₁ w₂ ⟨m.1, by omega⟩ hm⟩
              have hlast : walkConcat w₁ w₂ (Fin.last (k * (i + 1))) = w₂ (Fin.last k) := by
                rw [walkConcat_of_gt w₁ w₂ _ (by change k * i < k * (i + 1); omega)]
                congr 1
                ext
                simp [Fin.last]
                omega
              refine ⟨?_, Or.inr ?_⟩
              · rw [isSelfAvoiding_iff] at hsa1 ⊢
                intro p q hpq
                have hp_lt : p.1 ≤ k * i + k := by have := p.isLt; omega
                have hq_lt : q.1 ≤ k * i + k := by have := q.isLt; omega
                by_cases hp : p.1 ≤ k * i <;> by_cases hq : q.1 ≤ k * i
                · rw [walkConcat_of_le w₁ w₂ p hp, walkConcat_of_le w₁ w₂ q hq] at hpq
                  exact Fin.ext (by simpa using congrArg Fin.val (hsa1 hpq))
                · rw [walkConcat_of_le w₁ w₂ p hp, walkConcat_of_gt w₁ w₂ q (by omega)] at hpq
                  let b : Fin k := ⟨q.1 - k * i - 1, by omega⟩
                  have hb : (⟨q.1 - k * i, by omega⟩ : Fin (k + 1)) = b.succ :=
                    Fin.ext (by dsimp [b]; omega)
                  rw [hb] at hpq
                  have hmem : w₂ b.succ ∈ Finset.univ.image w₁ :=
                    Finset.mem_image.mpr ⟨⟨p.1, by omega⟩, Finset.mem_univ _, hpq⟩
                  exact absurd hmem ((avoidsInFirstSteps_iff k _ w₂).mp havA b)
                · rw [walkConcat_of_gt w₁ w₂ p (by omega), walkConcat_of_le w₁ w₂ q hq] at hpq
                  let a : Fin k := ⟨p.1 - k * i - 1, by omega⟩
                  have ha : (⟨p.1 - k * i, by omega⟩ : Fin (k + 1)) = a.succ :=
                    Fin.ext (by dsimp [a]; omega)
                  rw [ha] at hpq
                  have hmem : w₂ a.succ ∈ Finset.univ.image w₁ :=
                    Finset.mem_image.mpr ⟨⟨q.1, by omega⟩, Finset.mem_univ _, hpq.symm⟩
                  exact absurd hmem ((avoidsInFirstSteps_iff k _ w₂).mp havA a)
                · rw [walkConcat_of_gt w₁ w₂ p (by omega),
                    walkConcat_of_gt w₁ w₂ q (by omega)] at hpq
                  let a : Fin k := ⟨p.1 - k * i - 1, by omega⟩
                  let b : Fin k := ⟨q.1 - k * i - 1, by omega⟩
                  have ha : (⟨p.1 - k * i, by omega⟩ : Fin (k + 1)) = a.succ :=
                    Fin.ext (by dsimp [a]; omega)
                  have hb : (⟨q.1 - k * i, by omega⟩ : Fin (k + 1)) = b.succ :=
                    Fin.ext (by dsimp [b]; omega)
                  rw [ha, hb] at hpq
                  have hab : a = b := by
                    rcases lt_trichotomy a b with hlt | heq | hgt
                    · exact absurd hpq (hdist a b hlt)
                    · exact heq
                    · exact absurd hpq.symm (hdist b a hgt)
                  have : a.1 = b.1 := congrArg Fin.val hab
                  dsimp [a, b] at this
                  exact Fin.ext (by omega)
              · rw [hlast, hvis]
                exact (Finset.mem_filter.mp hgood).2
            · intro w₁ ⟨_, hgood1⟩
              let u := w₁ (Fin.last (k * i))
              let A := Finset.univ.image w₁
              let goodA := Finset.univ.filter (fun x : V =>
                1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤ alphaAvoid G k x A)
              have hA_card_nat : A.card ≤ ℓ := by
                have h1 : A.card ≤ k * i + 1 := by
                  refine Finset.card_image_le.trans ?_
                  simp
                have h2 : k * i ≤ (r - 1) * k := by
                  have hle : i ≤ r - 1 := by omega
                  calc k * i = i * k := Nat.mul_comm k i
                    _ ≤ (r - 1) * k := Nat.mul_le_mul_right k hle
                have h3 : (r - 1) * k + k = r * k := by
                  have : (r - 1) + 1 = r := by omega
                  calc (r - 1) * k + k = ((r - 1) + 1) * k := by ring
                    _ = r * k := by rw [this]
                omega
              have hA_bound : (A.card : ℝ) ≤
                  sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ)) :=
                (by exact_mod_cast hA_card_nat : (A.card : ℝ) ≤ (ℓ : ℝ)).trans hℓ
              have hE3 : 1 - sawBeta / 10 ≤
                  rwProb G u k (fun w₂ => w₂ (Fin.last k) ∈ goodA) :=
                ((lemma_good_set G hreg hmix hdk A hA_bound).2 u).2
              by_cases hi0 : i = 0
              · have hA_le_k : A.card ≤ k := by
                  have h1 : A.card ≤ k * i + 1 := by
                    refine Finset.card_image_le.trans ?_
                    simp
                  rw [hi0, Nat.mul_zero] at h1
                  omega
                have hE12 : 1 - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
                    rwProb G u k (fun w₂ =>
                      avoidsInFirstSteps k A w₂ ∧
                        (∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ)) := by
                  refine (claim_selfavoidingkwalk G hd_pos hreg hdk A hA_le_k u).trans ?_
                  exact rwProb_mono G u k fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
                have hcomb := rwProb_and_lower G hd_pos u k
                  (fun w₂ => avoidsInFirstSteps k A w₂ ∧
                    (∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ))
                  (fun w₂ => w₂ (Fin.last k) ∈ goodA)
                have hmono : rwProb G u k (fun w₂ =>
                      (avoidsInFirstSteps k A w₂ ∧
                        (∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ)) ∧
                        w₂ (Fin.last k) ∈ goodA) ≤
                    rwProb G u k (fun w₂ =>
                      avoidsInFirstSteps k A w₂ ∧
                        (∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ) ∧
                        w₂ (Fin.last k) ∈ goodA) :=
                  rwProb_mono G u k fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
                linarith
              · have halpha1 : 1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
                    alphaAvoid G k u (visitedPrefix k (i - 1) i (Nat.sub_le i 1) w₁) :=
                  hgood1.resolve_left hi0
                let Aprev := visitedPrefix k (i - 1) i (Nat.sub_le i 1) w₁
                let Slast : Finset V := Finset.univ.image fun m : Fin k =>
                  w₁ ⟨k * (i - 1) + 1 + m.1, by
                    have hmul : k * (i - 1) + k = k * i := by
                      have : (i - 1) + 1 = i := by omega
                      calc k * (i - 1) + k = k * ((i - 1) + 1) := by ring
                        _ = k * i := by rw [this]
                    omega⟩
                have hA_eq : A = Aprev ∪ Slast := by
                  ext x
                  simp only [A, Aprev, Slast, visitedPrefix, Finset.mem_union, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨t, rfl⟩
                    by_cases ht : t.1 ≤ k * (i - 1)
                    · exact Or.inl ⟨⟨t.1, by omega⟩, rfl⟩
                    · have hmul : k * (i - 1) + k = k * i := by
                        have : (i - 1) + 1 = i := by omega
                        calc k * (i - 1) + k = k * ((i - 1) + 1) := by ring
                          _ = k * i := by rw [this]
                      refine Or.inr ⟨⟨t.1 - (k * (i - 1) + 1), by omega⟩, ?_⟩
                      congr 1
                      ext
                      dsimp only
                      omega
                  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
                    · exact ⟨_, rfl⟩
                    · exact ⟨_, rfl⟩
                have hSlast_card : Slast.card ≤ k := by
                  refine Finset.card_image_le.trans ?_
                  simp
                have hE1 : 1 - sawBeta - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
                    rwProb G u k (avoidsInFirstSteps k A) := by
                  rw [hA_eq]
                  exact halpha1.trans (alphaAvoid_le_of_card_le G hk_le_n u Aprev Slast hSlast_card)
                have hE2 : 1 - 200 * (k : ℝ) ^ 2 / (G.maxDegree : ℝ) ≤
                    rwProb G u k (fun w₂ => ∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ) := by
                  refine (claim_selfavoidingkwalk G hd_pos hreg hdk ∅ (Nat.zero_le k) u).trans ?_
                  exact rwProb_mono G u k fun _ hw => hw.1
                have hcomb := rwProb_and3_lower G hd_pos u k
                  (avoidsInFirstSteps k A)
                  (fun w₂ => ∀ a b : Fin k, a < b → w₂ a.succ ≠ w₂ b.succ)
                  (fun w₂ => w₂ (Fin.last k) ∈ goodA)
                linarith
          have h12β_nn : 0 ≤ 1 - 2 * sawBeta := by linarith
          exact (mul_le_mul_of_nonneg_right hih h12β_nn).trans hstep_prob
      have hr_prob : (1 - 2 * sawBeta) ^ r ≤ rwProb G v (k * r) IsSelfAvoiding :=
        (hind r le_rfl).trans (rwProb_mono G v (k * r) fun _ hw => hw.1)
      have hℓ_prob : rwProb G v (k * r) IsSelfAvoiding ≤ rwProb G v ℓ IsSelfAvoiding := by
        obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hℓ_le_rk
        rw [hd_eq]
        have hpre := rwProb_prefix G hd_pos v ℓ d IsSelfAvoiding
        rw [← hpre]
        refine rwProb_mono G v (ℓ + d) fun w hw => ?_
        rw [isSelfAvoiding_iff] at hw ⊢
        intro a b hab
        have hEq := hw hab
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      have hexp_base : Real.exp (-4 * sawBeta) ≤ 1 - 2 * sawBeta := by
        have h := exp_neg_two_mul_le_one_sub (x := 2 * sawBeta) (by linarith) (by linarith)
        have heq : -2 * (2 * sawBeta) = -4 * sawBeta := by ring
        rwa [heq] at h
      have hr_ub : (r : ℝ) ≤ 2 * sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ) ^ 2) := by
        have h1 : (r : ℝ) * (k : ℝ) ≤ 2 * (ℓ : ℝ) := by
          have : r * k ≤ 2 * ℓ := by omega
          exact_mod_cast this
        have h2 : (r : ℝ) * (k : ℝ) ≤
            2 * (sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) := by
          linarith
        rw [le_div_iff₀ (by positivity)]
        have h3 : (r : ℝ) * (k : ℝ) * (10 ^ 6 * (k : ℝ)) ≤
            2 * (sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) *
              (10 ^ 6 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : 2 * (sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ))) *
              (10 ^ 6 * (k : ℝ)) = 2 * sawBeta ^ 2 * (Fintype.card V : ℝ) := by
          field_simp [hk_pos.ne']
        linarith
      have hexp_final :
          Real.exp (-(sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2))) ≤
            (1 - 2 * sawBeta) ^ r := by
        calc Real.exp (-(sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2)))
            ≤ Real.exp ((r : ℝ) * (-4 * sawBeta)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : 4 * sawBeta * (r : ℝ) ≤
                  4 * sawBeta *
                    (2 * sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hr_ub (by linarith)
              have h2 : 4 * sawBeta *
                    (2 * sawBeta ^ 2 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ) ^ 2)) =
                  8 * sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ) ^ 2) := by ring
              have h3 : 8 * sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 6 * (k : ℝ) ^ 2) ≤
                  sawBeta ^ 3 * (Fintype.card V : ℝ) / (10 ^ 5 * (k : ℝ) ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : 0 ≤ sawBeta ^ 3 * (Fintype.card V : ℝ) * (k : ℝ) ^ 2 := by positivity
                linarith
              linarith
          _ = (Real.exp (-4 * sawBeta)) ^ r := Real.exp_nat_mul (-4 * sawBeta) r
          _ ≤ (1 - 2 * sawBeta) ^ r :=
              pow_le_pow_left₀ (Real.exp_pos _).le hexp_base r
      exact hexp_final.trans (hr_prob.trans hℓ_prob)

end Section34Results

end Papers.arxiv_2306_09157
