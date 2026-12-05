module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13317.Majority

/-!
# Median Property of Generalized Pell Graphs $\Pi_{n,k}$

This module defines `IsMedian` and `IsMedianGraph` and establishes **Proposition 5.7**
(`prp:median`, `main.tex:998-1001`) of `arXiv:2307.13317v2`: $\Pi_{n,k}$ is a median graph for all
$n \ge 0$ and $k \ge 2$ (`isMedianGraph_kPellGraph`), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-- A vertex `m` is a median of `x`, `y`, `z` in `G` if it lies on a shortest path between
each pair among `x`, `y`, `z`. -/
def IsMedian {V : Type*} (G : SimpleGraph V) (x y z m : V) : Prop :=
  G.dist x y = G.dist x m + G.dist m y ∧
    G.dist y z = G.dist y m + G.dist m z ∧
    G.dist z x = G.dist z m + G.dist m x

private lemma isMedian_iff {V : Type*} {G : SimpleGraph V} {x y z m : V} :
    IsMedian G x y z m ↔
      G.dist x y = G.dist x m + G.dist m y ∧
      G.dist y z = G.dist y m + G.dist m z ∧
      G.dist z x = G.dist z m + G.dist m x :=
  Iff.rfl

/-- A simple graph `G` is a median graph if it is connected and every triple of vertices has a
unique median. -/
def IsMedianGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y z : V, ∃! m : V, IsMedian G x y z m

private lemma isMedianGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsMedianGraph G ↔ G.Connected ∧ ∀ x y z : V, ∃! m : V, IsMedian G x y z m :=
  Iff.rfl

private theorem hammingDist_maj_eq {M : ℕ} (f g h : Fin M → Bool) :
    hammingDist f g =
      hammingDist f (fun i => boolMaj (f i) (g i) (h i)) +
      hammingDist (fun i => boolMaj (f i) (g i) (h i)) g := by
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> cases g i <;> cases h i <;> simp [boolMaj_def]

private theorem boolMaj_cost_le (a b c x : Bool) :
    (if a ≠ boolMaj a b c then 1 else 0) + (if b ≠ boolMaj a b c then 1 else 0) +
      (if c ≠ boolMaj a b c then 1 else 0) ≤
    (if a ≠ x then 1 else 0) + (if b ≠ x then 1 else 0) + (if c ≠ x then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp [boolMaj_def]

private theorem boolMaj_eq_of_cost_eq {a b c x : Bool}
    (h : (if a ≠ boolMaj a b c then 1 else 0) + (if b ≠ boolMaj a b c then 1 else 0) +
        (if c ≠ boolMaj a b c then 1 else 0) =
      (if a ≠ x then 1 else 0) + (if b ≠ x then 1 else 0) + (if c ≠ x then 1 else 0)) :
    x = boolMaj a b c := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp [boolMaj_def] at h ⊢

private theorem bool_eq_maj_of_dist_sum {M : ℕ} {f g h w : Fin M → Bool}
    (h1 : hammingDist f g = hammingDist f w + hammingDist w g)
    (h2 : hammingDist g h = hammingDist g w + hammingDist w h)
    (h3 : hammingDist h f = hammingDist h w + hammingDist w f) :
    w = fun i => boolMaj (f i) (g i) (h i) := by
  let maj : Fin M → Bool := fun i => boolMaj (f i) (g i) (h i)
  have hmaj_rot1 : maj = fun i => boolMaj (g i) (h i) (f i) := by
    funext i; dsimp only [maj]; cases f i <;> cases g i <;> cases h i <;> simp [boolMaj_def]
  have hmaj_rot2 : maj = fun i => boolMaj (h i) (f i) (g i) := by
    funext i; dsimp only [maj]; cases f i <;> cases g i <;> cases h i <;> simp [boolMaj_def]
  have htotal :
      2 * (hammingDist f w + hammingDist g w + hammingDist h w) =
      hammingDist f g + hammingDist g h + hammingDist h f := by
    have s1 := hammingDist_comm w g
    have s2 := hammingDist_comm w h
    have s3 := hammingDist_comm w f
    omega
  have htotalM :
      2 * (hammingDist f maj + hammingDist g maj + hammingDist h maj) =
      hammingDist f g + hammingDist g h + hammingDist h f := by
    have m1 : hammingDist f g = hammingDist f maj + hammingDist maj g := hammingDist_maj_eq f g h
    have m2 : hammingDist g h = hammingDist g maj + hammingDist maj h := by
      rw [hmaj_rot1]; exact hammingDist_maj_eq g h f
    have m3 : hammingDist h f = hammingDist h maj + hammingDist maj f := by
      rw [hmaj_rot2]; exact hammingDist_maj_eq h f g
    have s1 := hammingDist_comm maj g
    have s2 := hammingDist_comm maj h
    have s3 := hammingDist_comm maj f
    omega
  have heq :
      hammingDist f maj + hammingDist g maj + hammingDist h maj =
      hammingDist f w + hammingDist g w + hammingDist h w := by omega
  have hsum :
      ∑ i : Fin M,
        ((if f i ≠ maj i then 1 else 0) + (if g i ≠ maj i then 1 else 0) +
          (if h i ≠ maj i then 1 else 0)) =
      ∑ i : Fin M,
        ((if f i ≠ w i then 1 else 0) + (if g i ≠ w i then 1 else 0) +
          (if h i ≠ w i then 1 else 0)) := by
    simpa only [hammingDist, Finset.card_filter, Finset.sum_add_distrib] using heq
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      (if f i ≠ maj i then 1 else 0) + (if g i ≠ maj i then 1 else 0) +
        (if h i ≠ maj i then 1 else 0) ≤
      (if f i ≠ w i then 1 else 0) + (if g i ≠ w i then 1 else 0) +
        (if h i ≠ w i then 1 else 0) :=
    fun i _ => boolMaj_cost_le (f i) (g i) (h i) (w i)
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  funext i
  exact boolMaj_eq_of_cost_eq (hall i (Finset.mem_univ i))

/-- **Proposition 5.7** (`prp:median`, `main.tex:998-1001`):
For every $n \ge 0$ (in particular $n \ge 1$) and $k \ge 2$, $\Pi_{n,k}$ is a median graph. -/
theorem isMedianGraph_kPellGraph {n k : ℕ} (hk : 2 ≤ k) :
    IsMedianGraph (kPellGraph n k) := by
  rw [isMedianGraph_iff]
  refine ⟨connected_kPellGraph hk, fun x y z => ?_⟩
  obtain ⟨m, hm⟩ := exists_phiPrime_eq_maj hk x y z
  refine ⟨m, ?_, ?_⟩
  · dsimp only
    rw [isMedian_iff]
    simp only [dist_kPellGraph_eq_hammingDist_phiPrime hk, hm]
    have hrot1 :
        (fun i => boolMaj (phiPrime hk x i) (phiPrime hk y i) (phiPrime hk z i)) =
        (fun i => boolMaj (phiPrime hk y i) (phiPrime hk z i) (phiPrime hk x i)) := by
      funext i
      cases phiPrime hk x i <;> cases phiPrime hk y i <;> cases phiPrime hk z i <;>
        simp [boolMaj_def]
    have hrot2 :
        (fun i => boolMaj (phiPrime hk x i) (phiPrime hk y i) (phiPrime hk z i)) =
        (fun i => boolMaj (phiPrime hk z i) (phiPrime hk x i) (phiPrime hk y i)) := by
      funext i
      cases phiPrime hk x i <;> cases phiPrime hk y i <;> cases phiPrime hk z i <;>
        simp [boolMaj_def]
    refine ⟨hammingDist_maj_eq _ _ _, ?_, ?_⟩
    · rw [hrot1]; exact hammingDist_maj_eq _ _ _
    · rw [hrot2]; exact hammingDist_maj_eq _ _ _
  · intro m' hm'
    rw [isMedian_iff] at hm'
    simp only [dist_kPellGraph_eq_hammingDist_phiPrime hk] at hm'
    apply phiPrime_injective hk
    rw [hm]
    exact bool_eq_maj_of_dist_sum hm'.1 hm'.2.1 hm'.2.2

end Papers.arxiv_2307_13317
