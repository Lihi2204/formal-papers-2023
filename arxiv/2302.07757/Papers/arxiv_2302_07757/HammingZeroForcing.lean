module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.HammingUpper
import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Zero Forcing Number of Hamming Graphs (Lower Bound and Exact Formula)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
lower bound and combined exact formula for the zero forcing number of the $q$-ary Hamming graph
$H(n, q)$ (`SimpleGraph.uniformHammingGraph n q`) in Subsection 4.3
of `arXiv:2302.07757` (*On the diameter and zero forcing number of some graph classes in the
Johnson, Grassmann and Hamming association scheme*), establishing
$Z(H(n, q)) = \frac{1}{2}(q^n + (q - 2)^n)$ for $n \ge 1, q \ge 2$.

## Main declarations

- `Papers.arxiv_2302_07757.zeroForcingNumber_hammingGraph_ge`:
  $\frac{1}{2}(q^n + (q - 2)^n) \le Z(H(n, q))$ via `SimpleGraph.symmPattern` over $\mathbb{F}_2$
  and `SimpleGraph.maxNullity_le_zeroForcingNumber`.
- `Papers.arxiv_2302_07757.zeroForcingNumber_hammingGraph`:
  $Z(H(n, q)) = \frac{1}{2}(q^n + (q - 2)^n)$ ($n \ge 1, q \ge 2$), combining the upper bound
  from `Papers.arxiv_2302_07757.HammingUpper` with `zeroForcingNumber_hammingGraph_ge`.

## Source correspondence

- `main.tex`, Subsection 4.3 (,
  lines 626–876): lower bound and main theorem of Theorem 17.
- Lemma 16 and the upper bound of Theorem 17 are formalized in
  `Papers.arxiv_2302_07757.HammingUpper`.
- Lemma  ($M^{\mathbb{F}}(G) \le Z(G)$) is formalized upstream in
  `PaperLib.Combinatorics.LeakyForcing.NullityBound` as
  `SimpleGraph.maxNullity_le_zeroForcingNumber`.

## Formalization Notes

- See `Papers.arxiv_2302_07757.HammingUpper` (`sum_even_choose_two_mul_errata`) for the
  summand indexing typo in Lemma 16.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph Finset

/-! ### Lower Bound on `Z(H(n, q))` and Main Theorem -/

section LowerBound

private abbrev consTuple {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) : Fin (n + 1) → Fin q :=
  Fin.cons (α := fun _ ↦ Fin q) c x

private abbrev tailTuple {n q : ℕ} (y : Fin (n + 1) → Fin q) : Fin n → Fin q :=
  fun i ↦ y i.succ

@[simp] private lemma consTuple_zero {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) :
    consTuple c x 0 = c := rfl

@[simp] private lemma tailTuple_consTuple {n q : ℕ} (c : Fin q) (x : Fin n → Fin q) :
    tailTuple (consTuple c x) = x := rfl

private lemma consTuple_self_tail {n q : ℕ} (y : Fin (n + 1) → Fin q) :
    consTuple (y 0) (tailTuple y) = y := by
  ext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma finrank_ker_le_zeroForcingNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V (ZMod 2)} (hM : M ∈ G.symmPattern (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' M)) ≤ G.zeroForcingNumber := by
  rw [show Matrix.toLin' M = M.mulVecLin by ext v i; simp]
  open PaperLib.SimpleGraph in
  exact (le_maxNullity hM).trans (maxNullity_le_zeroForcingNumber G _)

private def hammingSumMatrix (n q : ℕ) : Matrix (Fin n → Fin q) (Fin n → Fin q) (ZMod 2) :=
  fun x y ↦ if x = y then (n : ZMod 2) else if hammingDist x y = 1 then 1 else 0

private lemma hammingSumMatrix_mem_symmPattern (n q : ℕ) :
    hammingSumMatrix n q ∈ (uniformHammingGraph n q).symmPattern (ZMod 2) := by
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨by ext i j; simp [hammingSumMatrix, eq_comm, hammingDist_comm], fun i j hij ↦ ?_⟩
  rw [uniformHammingGraph_adj_iff_hammingDist_eq_one]
  simp [hammingSumMatrix, hij]

private lemma mulVec_hammingSumMatrix {n q : ℕ} (v : (Fin n → Fin q) → ZMod 2)
    (x : Fin n → Fin q) :
    (hammingSumMatrix n q).mulVec v x =
      ∑ r : Fin n, ∑ c : Fin q, v (Function.update x r c) := by
  let P : Fin n → Fin q → Fin n → Fin q := fun r c ↦ Function.update x r c
  have hP_inj :
      ∀ r₁ c₁ r₂ c₂, c₁ ≠ x r₁ → c₂ ≠ x r₂ → P r₁ c₁ = P r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂ := by
    intro r₁ c₁ r₂ c₂ h1 h2 heq
    have hr : r₁ = r₂ := by_contra fun hne ↦ h1 (by simpa [P, hne] using congrFun heq r₁)
    subst hr
    exact ⟨rfl, by simpa [P] using congrFun heq r₁⟩
  have h_adj_iff :
      ∀ y, (uniformHammingGraph n q).Adj x y ↔ ∃ r c, c ≠ x r ∧ y = P r c := fun y ↦ by
    rw [uniformHammingGraph_adj_iff_hammingDist_eq_one, hammingDist]
    constructor
    · intro hcard
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      refine ⟨r, y r, fun h ↦ by
        have := Finset.mem_singleton_self r
        rw [← hr] at this
        simp [h] at this, ?_⟩
      ext j
      by_cases hj : j = r
      · subst hj; simp [P]
      · have hnot : j ∉ Finset.univ.filter fun i ↦ x i ≠ y i := by rw [hr]; simp [hj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [P, hj, hnot]
    · rintro ⟨r, c, hne, rfl⟩
      have hflt : (Finset.univ.filter fun i ↦ x i ≠ P r c i) = {r} := by
        ext j
        by_cases hj : j = r <;> simp [P, hj, hne.symm]
      rw [hflt, Finset.card_singleton]
  have hlhs : (hammingSumMatrix n q).mulVec v x =
      (n : ZMod 2) * v x +
        ∑ y ∈ Finset.univ.filter (fun y ↦ (uniformHammingGraph n q).Adj x y), v y := by
    change (∑ y, hammingSumMatrix n q x y * v y) = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      show hammingSumMatrix n q x x = (n : ZMod 2) by simp [hammingSumMatrix]]
    congr 1
    rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ((uniformHammingGraph n q).loopless.irrefl x)),
      zero_add]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp only [uniformHammingGraph_adj_iff_hammingDist_eq_one, hammingSumMatrix, hne, ↓reduceIte]
    split_ifs <;> simp
  have hrhs : (∑ r : Fin n, ∑ c : Fin q, v (P r c)) =
      (n : ZMod 2) * v x + ∑ r : Fin n, ∑ c : Fin q, if c = x r then 0 else v (P r c) := by
    have hrow : ∀ r : Fin n, (∑ c : Fin q, v (P r c)) =
        v x + ∑ c : Fin q, if c = x r then 0 else v (P r c) := fun r ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x r)),
        ← Finset.add_sum_erase Finset.univ (fun c ↦ if c = x r then 0 else v (P r c))
          (Finset.mem_univ (x r)),
        show P r (x r) = x by simp [P], ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      congr 1
      exact Finset.sum_congr rfl fun c hc ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hc)).symm
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum_adj :
      (∑ y ∈ Finset.univ.filter (fun y ↦ (uniformHammingGraph n q).Adj x y), v y) =
        ∑ r : Fin n, ∑ c : Fin q, if c = x r then 0 else v (P r c) := by
    rw [show (∑ r : Fin n, ∑ c : Fin q, if c = x r then 0 else v (P r c)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin q ↦ p.2 ≠ x p.1), v (P p.1 p.2) by
      rw [← Fintype.sum_prod_type
        (f := fun p : Fin n × Fin q ↦ if p.2 = x p.1 then 0 else v (P p.1 p.2)),
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.2 = x p.1 <;> simp [hp]]
    refine (Finset.sum_bij (fun p _ ↦ P p.1 p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (h_adj_iff (P p.1 p.2)).mpr ⟨p.1, p.2, hp, rfl⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        obtain ⟨hr, hc⟩ := hP_inj p₁.1 p₁.2 p₂.1 p₂.2 hp₁ hp₂ heq
        exact Prod.ext hr hc)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨r, c, hne, rfl⟩ := (h_adj_iff y).mp hy
        exact ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
      fun _ _ ↦ rfl).symm
  rw [hlhs, hrhs, hsum_adj]

private lemma mulVec_hammingSumMatrix_succ {n q : ℕ}
    (v : (Fin (n + 1) → Fin q) → ZMod 2) (c : Fin q) (x : Fin n → Fin q) :
    (hammingSumMatrix (n + 1) q).mulVec v (consTuple c x) =
      (∑ c' : Fin q, v (consTuple c' x)) +
        (hammingSumMatrix n q).mulVec (fun y ↦ v (consTuple c y)) x := by
  rw [mulVec_hammingSumMatrix, Fin.sum_univ_succ, mulVec_hammingSumMatrix]
  congr 1
  · exact Finset.sum_congr rfl fun c' _ ↦
      congrArg v (by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i)
  · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c' _ ↦ congrArg v (by
      ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      by_cases hj : j = r <;> simp [consTuple, hj])

private def prodFun {n q : ℕ} (f : Fin n → (Fin q → ZMod 2)) (x : Fin n → Fin q) : ZMod 2 :=
  ∏ r : Fin n, f r (x r)

private lemma prodFun_linearIndependent {n q : ℕ} {ι : Fin n → Type*} [∀ r, Finite (ι r)]
    (b : ∀ r : Fin n, ι r → (Fin q → ZMod 2))
    (hb : ∀ r : Fin n, LinearIndependent (ZMod 2) (b r)) :
    LinearIndependent (ZMod 2) (fun σ : (∀ r : Fin n, ι r) ↦ prodFun (fun r ↦ b r (σ r))) := by
  classical
  induction n with
  | zero =>
    exact LinearIndependent.of_subsingleton (fun r ↦ Fin.elim0 r) fun h ↦ by
      have := congrFun h Fin.elim0
      simp [prodFun] at this
  | succ n ih =>
    have : ∀ r, Fintype (ι r) := fun r ↦ Fintype.ofFinite (ι r)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let e : (∀ r : Fin (n + 1), ι r) ≃ ι 0 × (∀ r : Fin n, ι r.succ) :=
      { toFun := fun s ↦ (s 0, fun r ↦ s r.succ)
        invFun := fun p r ↦ Fin.cases p.1 p.2 r
        left_inv := fun s ↦ by ext r; exact Fin.cases rfl (fun _ ↦ rfl) r
        right_inv := fun p ↦ by ext <;> simp }
    have hcoeff0 : ∀ (i : ι 0) (x : Fin n → Fin q), ∑ τ : (∀ r : Fin n, ι r.succ),
        g (e.symm (i, τ)) * prodFun (fun r ↦ b r.succ (τ r)) x = 0 := fun i x ↦
      Fintype.linearIndependent_iff.mp (hb 0) (fun i' ↦ ∑ τ : (∀ r : Fin n, ι r.succ),
          g (e.symm (i', τ)) * prodFun (fun r ↦ b r.succ (τ r)) x) (by
        ext c
        have h : (∑ σ, g σ • prodFun (fun r ↦ b r (σ r))) (consTuple c x) = 0 := by
          rw [hg]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
        have h1 : (∑ σ, g σ * prodFun (fun r ↦ b r (σ r)) (consTuple c x)) =
            ∑ p : ι 0 × (∀ r : Fin n, ι r.succ),
              g (e.symm p) * prodFun (fun r ↦ b r.succ (p.2 r)) x * b 0 p.1 c := by
          refine Fintype.sum_equiv e _ _ fun s ↦ ?_
          rw [e.symm_apply_apply]
          simp [prodFun, Fin.prod_univ_succ, e]
          ring
        rw [← h, h1, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _) i
    have htau0 : ∀ i τ, g (e.symm (i, τ)) = 0 := fun i ↦
      Fintype.linearIndependent_iff.mp (ih (fun r ↦ b r.succ) (fun r ↦ hb r.succ)) _ (by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact hcoeff0 i x)
    intro σ
    simpa [e.symm_apply_apply] using htau0 (e σ).1 (e σ).2

private lemma zmod2_cast_of_even {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

private lemma zmod2_cast_of_odd {k : ℕ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add,
    Nat.cast_one]

private lemma finset_card_filter_zero_eq_even {n q : ℕ} (hq : 2 ≤ q) :
    (Finset.univ.filter fun σ : Fin n → Fin q ↦
      Even (Finset.univ.filter fun r : Fin n ↦ σ r = ⟨0, by omega⟩).card).card =
      ∑ k ∈ (Finset.range (n + 1)).filter Even, n.choose k * (q - 1) ^ (n - k) := by
  let q0 : Fin q := ⟨0, by omega⟩
  let fσ : (Fin n → Fin q) → Finset (Fin n) := fun σ ↦ Finset.univ.filter fun r ↦ σ r = q0
  let fiber (s : Finset (Fin n)) := Finset.univ.filter fun σ : Fin n → Fin q ↦ fσ σ = s
  have hfiber_card : ∀ s : Finset (Fin n), (fiber s).card = (q - 1) ^ (n - s.card) := fun s ↦ by
    let R := {c : Fin q // c ≠ q0}
    have hR : Fintype.card R = q - 1 := by
      have hcard := Fintype.card_subtype_compl (fun c : Fin q ↦ c = q0)
      have h0 : Fintype.card {c : Fin q // c = q0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨q0, rfl⟩, fun ⟨c, hc⟩ ↦ Subtype.ext hc⟩
      rw [h0, Fintype.card_fin] at hcard
      exact hcard
    let e : {σ : Fin n → Fin q // σ ∈ fiber s} ≃ (∀ _ : {i : Fin n // i ∉ s}, R) :=
      { toFun := fun σ i ↦ ⟨σ.1 i.1, fun h0 ↦ i.2 ((Finset.ext_iff.mp
          (Finset.mem_filter.mp σ.2).2 i.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))⟩
        invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ s then q0 else (f ⟨i, hi⟩).1, by
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, fσ]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · simp [hi]
          · simp [hi, (f ⟨i, hi⟩).2]⟩
        left_inv := fun σ ↦ by
          ext i
          have hs := (Finset.mem_filter.mp σ.2).2
          dsimp
          split_ifs with hi <;> [rw [← hs] at hi; rfl]
          exact (congrArg Fin.val (Finset.mem_filter.mp hi).2).symm
        right_inv := fun f ↦ by ext i; simp [i.2] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, hR, Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ s), Fintype.card_fin,
      Fintype.card_coe]
  rw [Finset.card_eq_sum_card_fiberwise (f := fσ) (t := Finset.univ.filter fun s ↦ Even s.card)
    (fun σ hσ ↦ by simpa using hσ)]
  have hfib : (∑ s ∈ Finset.univ.filter fun s : Finset (Fin n) ↦ Even s.card,
      ((Finset.univ.filter fun σ : Fin n → Fin q ↦ Even (fσ σ).card).filter
        (fun σ ↦ fσ σ = s)).card) =
      ∑ s ∈ Finset.univ.filter fun s : Finset (Fin n) ↦ Even s.card, (fiber s).card :=
    Finset.sum_congr rfl fun s hs ↦ congrArg Finset.card (by
      ext σ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h ↦ ⟨by simpa [h] using (Finset.mem_filter.mp hs).2, h⟩⟩)
  rw [hfib, show ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card), (fiber s).card =
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k), (fiber s).card by
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun s h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2))]
    refine Finset.sum_congr (by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun h ↦ ⟨s.card, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), h⟩, rfl⟩,
        fun ⟨_, ⟨_, hk⟩, hsk⟩ ↦ hsk ▸ hk⟩) fun _ _ ↦ rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun s hs ↦ by rw [hfiber_card s, (Finset.mem_filter.mp hs).2]),
    Finset.sum_const, smul_eq_mul,
    show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) by ext; simp,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma lowerBound_odd {n q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) :
    (q ^ n + (q - 2) ^ n) / 2 ≤
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q))) := by
  let q0 : Fin q := ⟨0, by omega⟩
  let basisFun : Fin q → (Fin q → ZMod 2) := fun i ↦
    if i = q0 then (fun _ ↦ 1) else Pi.single i 1 + Pi.single q0 1
  have hsum_q : (∑ _ : Fin q, (1 : ZMod 2)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      zmod2_cast_of_odd hodd]
  have hb_sum : ∀ i : Fin q, i ≠ q0 → (∑ c : Fin q, basisFun i c) = 0 := fun i hi ↦ by
    simp [basisFun, hi, Finset.sum_add_distrib, CharTwo.add_self_eq_zero]
  have hli : LinearIndependent (ZMod 2) basisFun := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g q0 = 0 := by
      have hsum := congrArg (fun f : Fin q → ZMod 2 ↦ ∑ c : Fin q, f c) hg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.sum_const_zero] at hsum
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q0),
        show (∑ c : Fin q, g q0 * basisFun q0 c) = g q0 by
          rw [← Finset.mul_sum]; simp [basisFun, hsum_q],
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [← Finset.mul_sum, hb_sum i (Finset.ne_of_mem_erase hi), mul_zero]),
        add_zero] at hsum
      exact hsum
    intro i
    by_cases hi : i = q0
    · exact hi ▸ hg0
    · have hc := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hterm : ∀ j : Fin q, g j * basisFun j i = if j = i then g i else 0 := fun j ↦ by
        by_cases hj0 : j = q0
        · simp [hj0, hg0, Ne.symm hi]
        · by_cases hji : j = i
          · subst hji; simp [basisFun, hj0]
          · simp [basisFun, hj0, hji, Ne.symm hi]
      simpa [hterm] using hc
  have hprod_li := prodFun_linearIndependent (fun _ : Fin n ↦ basisFun) (fun _ ↦ hli)
  let I : Finset (Fin n → Fin q) :=
    Finset.univ.filter fun σ : Fin n → Fin q ↦ Even (Finset.univ.filter fun r ↦ σ r = q0).card
  have hI_ker : ∀ σ : I, prodFun (fun r ↦ basisFun (σ.1 r)) ∈
      LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q)) := by
    intro σ
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    ext x
    rw [mulVec_hammingSumMatrix, Pi.zero_apply]
    have hterm : ∀ r : Fin n,
        (∑ c : Fin q, prodFun (fun i ↦ basisFun (σ.1 i)) (Function.update x r c)) =
          if σ.1 r = q0 then prodFun (fun i ↦ basisFun (σ.1 i)) x else 0 := fun r ↦ by
      have hupd : ∀ c : Fin q, prodFun (fun i ↦ basisFun (σ.1 i)) (Function.update x r c) =
          basisFun (σ.1 r) c * ∏ i ∈ Finset.univ.erase r, basisFun (σ.1 i) (x i) := fun c ↦ by
        rw [prodFun, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
          Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      simp_rw [hupd, ← Finset.sum_mul]
      by_cases hr0 : σ.1 r = q0
      · have hb0 : basisFun (σ.1 r) = fun _ ↦ (1 : ZMod 2) := by simp [basisFun, hr0]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h), hb0, hsum_q, one_mul, prodFun,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp [hb0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), hb_sum _ hr0, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      zmod2_cast_of_even (Finset.mem_filter.mp σ.2).2, zero_mul]
  let f : I → LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q)) :=
    fun σ ↦ ⟨prodFun (fun r ↦ basisFun (σ.1 r)), hI_ker σ⟩
  have hle_card := ((hprod_li.comp Subtype.val Subtype.val_injective).codRestrict _ hI_ker :
    LinearIndependent (ZMod 2) f).fintype_card_le_finrank
  rwa [Fintype.card_coe, finset_card_filter_zero_eq_even hq,
    sum_even_choose_mul_pow_div_two hq] at hle_card

private lemma hammingSumMatrix_mulVec_self_eq_zero {n q : ℕ} (hev : Even q)
    (w : (Fin n → Fin q) → ZMod 2) :
    (hammingSumMatrix n q).mulVec ((hammingSumMatrix n q).mulVec w) = 0 := by
  ext x
  rw [mulVec_hammingSumMatrix, Pi.zero_apply]
  simp_rw [mulVec_hammingSumMatrix]
  have hpair : ∀ r c,
      (∑ r' : Fin n, ∑ c' : Fin q, w (Function.update (Function.update x r c) r' c')) =
      (∑ c' : Fin q, w (Function.update x r c')) +
        ∑ r' ∈ Finset.univ.erase r, ∑ c' : Fin q,
          w (Function.update (Function.update x r c) r' c') := fun r c ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    exact Finset.sum_congr rfl fun c' _ ↦ by rw [Function.update_idem]
  simp_rw [hpair, Finset.sum_add_distrib]
  have h1 : (∑ r : Fin n, ∑ _ : Fin q, ∑ c' : Fin q, w (Function.update x r c')) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        zmod2_cast_of_even hev, zero_mul]
  let g : Fin n → Fin n → ZMod 2 := fun r r' ↦
    ∑ c : Fin q, ∑ c' : Fin q, w (Function.update (Function.update x r c) r' c')
  have h2 : (∑ r : Fin n, ∑ c : Fin q,
      ∑ r' ∈ Finset.univ.erase r, ∑ c' : Fin q,
        w (Function.update (Function.update x r c) r' c')) = 0 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase _)]
    have h_off : (∑ r : Fin n, ∑ r' ∈ Finset.univ.erase r, g r r') =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), g p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      exact Finset.sum_congr rfl fun r' hr' ↦ by simp [(Finset.ne_of_mem_erase hr').symm]
    change (∑ r : Fin n, ∑ r' ∈ Finset.univ.erase r, g r r') = 0
    rw [h_off]
    let S₁ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    let S₂ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
    have hbij : ∑ p ∈ S₁, g p.1 p.2 = ∑ p ∈ S₂, g p.1 p.2 :=
      Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [S₁, S₂] using hp)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by simpa [S₁, S₂] using hp, rfl⟩)
        (fun p hp ↦ by
          dsimp [g]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Function.update_comm (ne_of_lt (Finset.mem_filter.mp hp).2)])
    rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = S₁ ∪ S₂ by
        ext p
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt,
      Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega),
      ← hbij, CharTwo.add_self_eq_zero]
  rw [h1, h2, add_zero]

private lemma lowerBound_even {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hev : Even q) :
    (q ^ n + (q - 2) ^ n) / 2 ≤
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q))) := by
  classical
  let q0 : Fin q := ⟨0, by omega⟩
  let qLast : Fin q := ⟨q - 1, by omega⟩
  have hLast0 : qLast ≠ q0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [qLast, q0] at this; omega
  let b0 : Fin q → ZMod 2 := fun _ ↦ 1
  let e0 : Fin q → ZMod 2 := Pi.single q0 1
  let b' : Fin (q - 2) → (Fin q → ZMod 2) :=
    fun j ↦ Pi.single q0 1 + Pi.single ⟨j.1 + 1, by omega⟩ 1
  have hsum_b0 : (∑ c : Fin q, b0 c) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      zmod2_cast_of_even hev]
  have hsum_b' : ∀ j : Fin (q - 2), (∑ c : Fin q, b' j c) = 0 := fun j ↦ by
    simp [b', Finset.sum_add_distrib, CharTwo.add_self_eq_zero]
  have hsum_e0 : (∑ c : Fin q, e0 c) = 1 := by simp [e0]
  have hexists_vec : ∀ n ≥ 1,
      ∃ (m : ℕ) (v : Fin m → ((Fin n → Fin q) → ZMod 2)),
        2 * m = q ^ n + (q - 2) ^ n ∧ LinearIndependent (ZMod 2) v ∧
        ∀ k : Fin m, (hammingSumMatrix n q).mulVec (v k) = 0 := by
    intro n' hn'
    induction n', hn' using Nat.le_induction with
    | base =>
      let b : Fin ((q - 2) + 1) → (Fin q → ZMod 2) :=
        Fin.cases (motive := fun _ ↦ Fin q → ZMod 2) b0 b'
      have hb_li : LinearIndependent (ZMod 2) b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg0 : g 0 = 0 := by
          have h := congrFun hg qLast
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Fin.sum_univ_succ] at h
          have hrest : ∑ j : Fin (q - 2), g j.succ * b j.succ qLast = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hne2 : qLast ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp [qLast] at this; omega
              simp [b, b', hLast0, hne2]
          change g 0 * b0 qLast + ∑ j : Fin (q - 2), g j.succ * b j.succ qLast = 0 at h
          simpa [b0, hrest] using h
        intro i
        refine Fin.cases hg0 (fun j ↦ ?_) i
        have h := congrFun hg ⟨j.1 + 1, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_succ, hg0, zero_mul, zero_add] at h
        have hterm : ∀ j' : Fin (q - 2), g j'.succ * b j'.succ ⟨j.1 + 1, by omega⟩ =
            if j' = j then g j.succ else 0 := fun j' ↦ by
          by_cases hjj : j' = j
          · subst hjj; simp [b, b', q0]
          · have hne : (⟨j'.1 + 1, by omega⟩ : Fin q) ≠ ⟨j.1 + 1, by omega⟩ :=
              fun heq ↦ hjj (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
            rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hjj]
            simp [b, b', q0, Ne.symm hne]
        simpa [hterm] using h
      let eFin : Fin (q - 1) ≃ Fin ((q - 2) + 1) := finCongr (by omega)
      refine ⟨q - 1, fun j x ↦ b (eFin j) (x 0), by simp; omega, ?_, fun j ↦ ?_⟩
      · let T : (Fin q → ZMod 2) →ₗ[ZMod 2] ((Fin 1 → Fin q) → ZMod 2) :=
          { toFun := fun g x ↦ g (x 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact (hb_li.comp eFin eFin.injective).map' T (Submodule.eq_bot_iff _ |>.mpr fun g hg ↦ by
          ext c; exact congrFun (LinearMap.mem_ker.mp hg) (fun _ ↦ c))
      · ext x
        rw [mulVec_hammingSumMatrix, Fin.sum_univ_one, Pi.zero_apply]
        simp_rw [Function.update_self]
        exact Fin.cases (motive := fun i ↦ ∑ c : Fin q, b i c = 0) hsum_b0 hsum_b' (eFin j)
    | succ n' hn' ih =>
      obtain ⟨m, v, hm, hv_li, hv_ker⟩ := ih
      let S_idx := (Fin (q - 2) × Fin m) ⊕ (Fin n' → Fin q)
      let lift1 : (Fin (q - 2) × Fin m) → ((Fin (n' + 1) → Fin q) → ZMod 2) :=
        fun p y ↦ b' p.1 (y 0) * v p.2 (tailTuple y)
      let lift2 : (Fin n' → Fin q) → ((Fin (n' + 1) → Fin q) → ZMod 2) :=
        fun w y ↦ b0 (y 0) * (if tailTuple y = w then 1 else 0) +
          e0 (y 0) *
            (hammingSumMatrix n' q).mulVec (fun z ↦ if z = w then 1 else 0) (tailTuple y)
      let W := Sum.elim lift1 lift2
      have hW_ker : ∀ s : S_idx, (hammingSumMatrix (n' + 1) q).mulVec (W s) = 0 := by
        intro s
        cases s with
        | inl p =>
          ext y
          rw [← consTuple_self_tail y, mulVec_hammingSumMatrix_succ, Pi.zero_apply]
          change (∑ c' : Fin q, lift1 p (consTuple c' (tailTuple y))) +
            (hammingSumMatrix n' q).mulVec
              (fun z ↦ lift1 p (consTuple (y 0) z)) (tailTuple y) = 0
          rw [show (∑ c' : Fin q, lift1 p (consTuple c' (tailTuple y))) = 0 by
              simp only [lift1, consTuple_zero, tailTuple_consTuple, ← Finset.sum_mul, hsum_b',
                zero_mul],
            show (hammingSumMatrix n' q).mulVec
                (fun z ↦ lift1 p (consTuple (y 0) z)) (tailTuple y) = 0 by
              simp only [lift1, consTuple_zero, tailTuple_consTuple]
              rw [show (fun z : Fin n' → Fin q ↦ b' p.1 (y 0) * v p.2 z) =
                  b' p.1 (y 0) • v p.2 from rfl,
                Matrix.mulVec_smul, hv_ker p.2, Pi.smul_apply, Pi.zero_apply, smul_zero],
            add_zero]
        | inr w =>
          ext y
          rw [← consTuple_self_tail y, mulVec_hammingSumMatrix_succ, Pi.zero_apply]
          change (∑ c' : Fin q, lift2 w (consTuple c' (tailTuple y))) +
            (hammingSumMatrix n' q).mulVec
              (fun z ↦ lift2 w (consTuple (y 0) z)) (tailTuple y) = 0
          let δw : (Fin n' → Fin q) → ZMod 2 := fun z ↦ if z = w then 1 else 0
          have h1 : (∑ c' : Fin q, lift2 w (consTuple c' (tailTuple y))) =
              (hammingSumMatrix n' q).mulVec δw (tailTuple y) := by
            have hsimp : ∀ c' : Fin q, lift2 w (consTuple c' (tailTuple y)) =
                b0 c' * δw (tailTuple y) +
                  e0 c' * (hammingSumMatrix n' q).mulVec δw (tailTuple y) :=
              fun _ ↦ rfl
            simp_rw [hsimp, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_b0, zero_mul, zero_add,
              hsum_e0, one_mul]
          have h2 : (hammingSumMatrix n' q).mulVec
              (fun z ↦ lift2 w (consTuple (y 0) z)) (tailTuple y) =
              (hammingSumMatrix n' q).mulVec δw (tailTuple y) := by
            rw [show (fun z : Fin n' → Fin q ↦ lift2 w (consTuple (y 0) z)) =
                b0 (y 0) • δw + e0 (y 0) • (hammingSumMatrix n' q).mulVec δw by
              ext z; simp [lift2, δw], Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hammingSumMatrix_mulVec_self_eq_zero hev δw, smul_zero, add_zero, Pi.smul_apply,
              smul_eq_mul, show b0 (y 0) = 1 from rfl, one_mul]
          rw [h1, h2, CharTwo.add_self_eq_zero]
      have hW_li : LinearIndependent (ZMod 2) W := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hinr : ∀ x : Fin n' → Fin q, g (Sum.inr x) = 0 := fun x ↦ by
          have h := congrFun hg (consTuple qLast x)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Fintype.sum_sum_type, Fintype.sum_prod_type] at h
          have hL : (∑ j : Fin (q - 2), ∑ k : Fin m,
              g (Sum.inl (j, k)) * lift1 (j, k) (consTuple qLast x)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
              have hne2 : qLast ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp [qLast] at this; omega
              simp [lift1, b', hLast0, hne2]
          have hR : (∑ w : Fin n' → Fin q, g (Sum.inr w) * lift2 w (consTuple qLast x)) =
              g (Sum.inr x) := by
            have hterm : ∀ w, g (Sum.inr w) * lift2 w (consTuple qLast x) =
                if w = x then g (Sum.inr x) else 0 := fun w ↦ by
              by_cases hwx : w = x <;> simp [lift2, b0, e0, hLast0, hwx, eq_comm]
            simp [hterm]
          change (∑ j, ∑ k, g (Sum.inl (j, k)) * lift1 (j, k) (consTuple qLast x)) +
            ∑ w, g (Sum.inr w) * lift2 w (consTuple qLast x) = 0 at h
          rwa [hL, zero_add, hR] at h
        intro s
        cases s with
        | inr w => exact hinr w
        | inl p =>
          have hsum_v : ∑ k : Fin m, g (Sum.inl (p.1, k)) • v k = 0 := by
            ext x
            have h := congrFun hg (consTuple ⟨p.1.1 + 1, by omega⟩ x)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              Fintype.sum_sum_type, Fintype.sum_prod_type] at h ⊢
            have hR : (∑ w : Fin n' → Fin q,
                g (Sum.inr w) * lift2 w (consTuple ⟨p.1.1 + 1, by omega⟩ x)) = 0 :=
              Finset.sum_eq_zero fun w _ ↦ by rw [hinr w, zero_mul]
            have hL : (∑ j : Fin (q - 2), ∑ k : Fin m,
                g (Sum.inl (j, k)) * lift1 (j, k) (consTuple ⟨p.1.1 + 1, by omega⟩ x)) =
                ∑ k : Fin m, g (Sum.inl (p.1, k)) * v k x := by
              have hterm : ∀ j : Fin (q - 2), (∑ k : Fin m,
                  g (Sum.inl (j, k)) * lift1 (j, k) (consTuple ⟨p.1.1 + 1, by omega⟩ x)) =
                  if j = p.1 then ∑ k : Fin m, g (Sum.inl (p.1, k)) * v k x else 0 :=
                fun j ↦ by
                  by_cases hjp : j = p.1
                  · subst hjp; simp [lift1, b', q0]
                  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjp]
                    exact Finset.sum_eq_zero fun k _ ↦ by
                      have hne : (⟨j.1 + 1, by omega⟩ : Fin q) ≠ ⟨p.1.1 + 1, by omega⟩ :=
                        fun h ↦ hjp (Fin.ext (by
                          have := congrArg Fin.val h; dsimp at this; omega))
                      simp [lift1, b', q0, Ne.symm hne]
              simp [hterm]
            change (∑ j, ∑ k, g (Sum.inl (j, k)) *
              lift1 (j, k) (consTuple ⟨p.1.1 + 1, by omega⟩ x)) +
              ∑ w, g (Sum.inr w) * lift2 w (consTuple ⟨p.1.1 + 1, by omega⟩ x) = 0 at h
            rwa [hL, hR, add_zero] at h
          exact Fintype.linearIndependent_iff.mp hv_li _ hsum_v p.2
      let e_fin : Fin ((q - 2) * m + q ^ n') ≃ S_idx :=
        (Fintype.equivFinOfCardEq (by simp [S_idx] : Fintype.card S_idx = _)).symm
      refine ⟨(q - 2) * m + q ^ n', W ∘ e_fin, ?_, hW_li.comp e_fin e_fin.injective,
        fun k ↦ hW_ker (e_fin k)⟩
      refine Int.ofNat_inj.mp ?_
      push_cast [Nat.cast_sub hq]
      have h2m : (2 : ℤ) * m = (q : ℤ) ^ n' + ((q : ℤ) - 2) ^ n' := by exact_mod_cast hm
      linear_combination ((q : ℤ) - 2) * h2m
  obtain ⟨m, v, hm, hv_li, hv_ker⟩ := hexists_vec n hn
  let f : Fin m → LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q)) :=
    fun k ↦ ⟨v k, LinearMap.mem_ker.mpr (by rw [Matrix.toLin'_apply]; exact hv_ker k)⟩
  have hle_card := (hv_li.codRestrict _ fun k ↦
    LinearMap.mem_ker.mpr (by rw [Matrix.toLin'_apply]; exact hv_ker k) :
    LinearIndependent (ZMod 2) f).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle_card
  rw [← hm, Nat.mul_div_cancel_left _ (by omega)]
  exact hle_card

/-- Lower bound on the zero forcing number of the $q$-ary Hamming graph $H(n, q)$:
$(q^n + (q - 2)^n) / 2 \le Z(H(n, q))$ for $n \ge 1$ and $q \ge 2$. -/
theorem zeroForcingNumber_hammingGraph_ge {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (q ^ n + (q - 2) ^ n) / 2 ≤ (uniformHammingGraph n q).zeroForcingNumber := by
  have hnull : (q ^ n + (q - 2) ^ n) / 2 ≤
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (hammingSumMatrix n q))) := by
    by_cases hodd : Odd q
    · exact lowerBound_odd hq hodd
    · exact lowerBound_even hn hq (Nat.not_odd_iff_even.mp hodd)
  exact hnull.trans (finrank_ker_le_zeroForcingNumber (hammingSumMatrix_mem_symmPattern n q))

/-- Exact zero forcing number of the $q$-ary Hamming graph $H(n, q)$:
$Z(H(n, q)) = (q^n + (q - 2)^n) / 2$ for $n \ge 1$ and $q \ge 2$. -/
theorem zeroForcingNumber_hammingGraph {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (uniformHammingGraph n q).zeroForcingNumber = (q ^ n + (q - 2) ^ n) / 2 :=
  le_antisymm (zeroForcingNumber_hammingGraph_le hn hq) (zeroForcingNumber_hammingGraph_ge hn hq)

end LowerBound

end Papers.arxiv_2302_07757
