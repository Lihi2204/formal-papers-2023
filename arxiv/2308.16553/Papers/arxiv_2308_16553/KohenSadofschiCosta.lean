module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16553.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Marshall Hall's Theorem and the Kohen–Sadofschi Costa Theorem

This module formalizes in Lean with standard axioms the even-order coprime seating couple theorem
of Kohen and Sadofschi Costa cited in the introduction of Meszka, Pasotti, and Pellegrini:

- **Marshall Hall's zero-sum theorem** (`marshallHall_zeroSum`): for any finite abelian group $G$
  of order $m$ and any family $b : \mathrm{Fin}\, m \to G$ with $\sum_i b_i = 0$, there exists a
  bijection $x : \mathrm{Fin}\, m \to G$ such that $i \mapsto x_i + b_i$ is also a bijection.
- **Unit subset-sum surjectivity in $\mathbb{Z}/n\mathbb{Z}$** (`exists_bool_subsetSum_zmod`,
  `exists_bool_zeroSum_of_coprime`): every element of $\mathbb{Z}/n\mathbb{Z}$ is a $\{0, 1\}$-sum
  of any family of $n$ units, yielding a sign assignment
  $\delta : \mathrm{Fin}\, n \to \mathrm{Bool}$ for coprime distances $d_i$ with
  $\sum_i (k_i - \delta_i d_i) = 0$ in $\mathbb{Z}/n\mathbb{Z}$ where $d_i = 2 k_i + 1$.
- **Kohen–Sadofschi Costa theorem** (`exists_disjointPairs_of_coprime`,
  `exists_isPerfectMatching_of_coprime`): for every $n \in \mathbb{N}$ and every multiset $L$ of
  $n$ integers in $[1, n]$ coprime with $2n$, there exists a perfect matching $F$ of $K_{2n}$ with
  $\ell(F) = L$.

## Main declarations

- `Papers.«arxiv-2308.16553».marshallHall_zeroSum`
- `Papers.«arxiv-2308.16553».exists_bool_subsetSum_zmod`
- `Papers.«arxiv-2308.16553».exists_bool_zeroSum_of_coprime`
- `Papers.«arxiv-2308.16553».exists_disjointPairs_of_coprime`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_coprime`

## Source correspondence

- Introduction, Theorem `\label{thm:KSC}` (`main.tex` lines 160–163):
  `exists_disjointPairs_of_coprime` and `exists_isPerfectMatching_of_coprime`, proved via
  Marshall Hall's theorem (`marshallHall_zeroSum`) and unit subset-sum surjectivity in
  $\mathbb{Z}/n\mathbb{Z}$ (`exists_bool_subsetSum_zmod`, `exists_bool_zeroSum_of_coprime`).
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Marshall Hall's Theorem for Finite Abelian Groups -/

private structure MHState {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (b' : Fin (r + 1) → G) (S W : Finset G) where
  x' : Fin (r + 1) → G
  u' : G
  jprev : Fin (r + 1)
  jcur : Fin (r + 1)
  hne : jprev ≠ jcur
  hinj_x : Function.Injective x'
  hu_not : u' ∉ Set.range x'
  hS : insert u' (Finset.univ.image x') = S
  hj_eq : x' jprev + b' jprev = x' jcur + b' jcur
  hW_img : (Finset.univ.erase jprev).image (fun i ↦ x' i + b' i) = W
  hW_inj : (Finset.univ.erase jprev : Set (Fin (r + 1))).InjOn (fun i ↦ x' i + b' i)

private def MHState.z {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s : MHState b' S W) : G :=
  s.x' s.jcur + b' s.jcur

private theorem MHState.z_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s : MHState b' S W) : s.z ∈ W :=
  (Finset.ext_iff.mp s.hW_img s.z).mp <|
    Finset.mem_image.mpr ⟨s.jcur, Finset.mem_erase.mpr ⟨s.hne.symm, Finset.mem_univ _⟩, rfl⟩

private theorem MHState.sum_invariant {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s : MHState b' S W) :
    s.u' + s.z + ∑ w ∈ W, w = (∑ g ∈ S, g) + ∑ i : Fin (r + 1), b' i := by
  have hu_img : s.u' ∉ Finset.univ.image s.x' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact s.hu_not ⟨i, hi⟩
  have hS_sum : ∑ g ∈ S, g = s.u' + ∑ i : Fin (r + 1), s.x' i := by
    calc
      ∑ g ∈ S, g = ∑ g ∈ insert s.u' (Finset.univ.image s.x'), g := by rw [s.hS]
      _ = s.u' + ∑ i : Fin (r + 1), s.x' i := by
        rw [Finset.sum_insert hu_img, Finset.sum_image (fun a _ b _ h ↦ s.hinj_x h)]
  have hW_sum : ∑ w ∈ W, w = ∑ i ∈ Finset.univ.erase s.jprev, (s.x' i + b' i) := by
    calc
      ∑ w ∈ W, w = ∑ w ∈ (Finset.univ.erase s.jprev).image (fun i ↦ s.x' i + b' i), w := by
        rw [s.hW_img]
      _ = ∑ i ∈ Finset.univ.erase s.jprev, (s.x' i + b' i) :=
        Finset.sum_image (fun a ha b hb h ↦ s.hW_inj ha hb h)
  have hadd_W :
      (s.x' s.jprev + b' s.jprev) + ∑ w ∈ W, w =
        (∑ i : Fin (r + 1), s.x' i) + ∑ i : Fin (r + 1), b' i := by
    rw [hW_sum, Finset.add_sum_erase Finset.univ (fun i ↦ s.x' i + b' i)
      (Finset.mem_univ s.jprev), Finset.sum_add_distrib]
  rw [MHState.z, ← s.hj_eq, hS_sum]
  calc
    s.u' + (s.x' s.jprev + b' s.jprev) + ∑ w ∈ W, w
        = s.u' + ((s.x' s.jprev + b' s.jprev) + ∑ w ∈ W, w) := by abel
    _ = s.u' + ((∑ i : Fin (r + 1), s.x' i) + ∑ i : Fin (r + 1), b' i) := by rw [hadd_W]
    _ = s.u' + (∑ i : Fin (r + 1), s.x' i) + ∑ i : Fin (r + 1), b' i := by abel

private theorem MHState.u_eq_iff_z_eq {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s₁ s₂ : MHState b' S W) :
    s₁.u' = s₂.u' ↔ s₁.z = s₂.z := by
  have h : s₁.u' + s₁.z = s₂.u' + s₂.z :=
    add_right_cancel (s₁.sum_invariant.trans s₂.sum_invariant.symm)
  exact ⟨fun hu ↦ add_left_cancel (hu ▸ h), fun hz ↦ add_right_cancel (hz ▸ h)⟩

private noncomputable def stepMH {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s : MHState b' S W) :
    { x1 : Fin (r + 1) → G //
      Function.Injective x1 ∧ Function.Injective (fun i ↦ x1 i + b' i) } ⊕
    MHState b' S W :=
  let x1 : Fin (r + 1) → G := Function.update s.x' s.jcur s.u'
  let z1 : G := s.u' + b' s.jcur
  have hx1_inj : Function.Injective x1 := by
    intro i j hij
    by_cases hi : i = s.jcur <;> by_cases hj : j = s.jcur
    · exact hi.trans hj.symm
    · simp only [x1, hi, Function.update_self, Function.update_of_ne hj] at hij
      exact False.elim (s.hu_not ⟨j, hij.symm⟩)
    · simp only [x1, hj, Function.update_self, Function.update_of_ne hi] at hij
      exact False.elim (s.hu_not ⟨i, hij⟩)
    · simp only [x1, Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact s.hinj_x hij
  have hW1_img : (Finset.univ.erase s.jcur).image (fun i ↦ x1 i + b' i) = W := by
    refine Eq.trans ?_ s.hW_img
    ext g
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [x1, Function.update_of_ne hi]
      by_cases hip : i = s.jprev
      · exact ⟨s.jcur, s.hne.symm, by rw [hip, s.hj_eq]⟩
      · exact ⟨i, hip, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hic : i = s.jcur
      · exact ⟨s.jprev, s.hne, by simp only [x1, Function.update_of_ne s.hne, s.hj_eq, hic]⟩
      · exact ⟨i, hic, by simp only [x1, Function.update_of_ne hic]⟩
  have hW1_inj :
      (Finset.univ.erase s.jcur : Set (Fin (r + 1))).InjOn (fun i ↦ x1 i + b' i) := by
    intro i hi j hj hij
    have hic : i ≠ s.jcur := (Finset.mem_erase.mp hi).1
    have hjc : j ≠ s.jcur := (Finset.mem_erase.mp hj).1
    simp only [x1, Function.update_of_ne hic, Function.update_of_ne hjc] at hij
    have hcur_mem : s.jcur ∈ (Finset.univ.erase s.jprev : Set (Fin (r + 1))) :=
      Finset.mem_erase.mpr ⟨s.hne.symm, Finset.mem_univ _⟩
    by_cases hip : i = s.jprev <;> by_cases hjp : j = s.jprev
    · exact hip.trans hjp.symm
    · rw [hip, s.hj_eq] at hij
      exact False.elim (hjc (s.hW_inj hcur_mem
        (Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩) hij).symm)
    · rw [hjp, s.hj_eq] at hij
      exact False.elim (hic (s.hW_inj
        (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ _⟩) hcur_mem hij))
    · exact s.hW_inj (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩) hij
  if hz : z1 ∈ W then
    have hex : ∃ j ∈ Finset.univ.erase s.jcur, x1 j + b' j = z1 :=
      Finset.mem_image.mp (hW1_img.symm ▸ hz)
    let jnext : Fin (r + 1) := hex.choose
    have hjnext_mem : jnext ∈ Finset.univ.erase s.jcur := hex.choose_spec.1
    have hjnext_eq : x1 jnext + b' jnext = z1 := hex.choose_spec.2
    have hu1_not : s.x' s.jcur ∉ Set.range x1 := by
      rintro ⟨i, hi⟩
      by_cases hic : i = s.jcur
      · simp only [x1, hic, Function.update_self] at hi
        exact s.hu_not ⟨s.jcur, hi.symm⟩
      · simp only [x1, Function.update_of_ne hic] at hi
        exact hic (s.hinj_x hi)
    have hS1 : insert (s.x' s.jcur) (Finset.univ.image x1) = S := by
      refine Eq.trans ?_ s.hS
      ext g
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inr ⟨s.jcur, rfl⟩
        · by_cases hic : i = s.jcur
          · left; simp [x1, hic]
          · right; exact ⟨i, by simp [x1, hic]⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inr ⟨s.jcur, by simp [x1]⟩
        · by_cases hic : i = s.jcur
          · left; rw [hic]
          · right; exact ⟨i, by simp [x1, hic]⟩
    .inr
      { x' := x1
        u' := s.x' s.jcur
        jprev := s.jcur
        jcur := jnext
        hne := (Finset.mem_erase.mp hjnext_mem).1.symm
        hinj_x := hx1_inj
        hu_not := hu1_not
        hS := hS1
        hj_eq := by simp only [x1, Function.update_self]; exact hjnext_eq.symm
        hW_img := hW1_img
        hW_inj := hW1_inj }
  else
    have hy1_inj : Function.Injective (fun i ↦ x1 i + b' i) := by
      intro i j hij
      by_cases hi : i = s.jcur <;> by_cases hj : j = s.jcur
      · exact hi.trans hj.symm
      · have hmem : x1 j + b' j ∈ W :=
          hW1_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
        rw [hi] at hij
        simp only [x1, Function.update_self] at hij
        exact False.elim (hz (by simpa [z1, x1, ← hij] using hmem))
      · have hmem : x1 i + b' i ∈ W :=
          hW1_img ▸ Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
        rw [hj] at hij
        simp only [x1, Function.update_self] at hij
        exact False.elim (hz (by simpa [z1, x1, hij] using hmem))
      · exact hW1_inj (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hij
    .inl ⟨x1, hx1_inj, hy1_inj⟩

private theorem stepMH_inr_spec {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} {s s' : MHState b' S W}
    (h : stepMH s = .inr s') :
    s'.x' = Function.update s.x' s.jcur s.u' ∧
    s'.u' = s.x' s.jcur ∧
    s'.jprev = s.jcur ∧
    s'.jcur ≠ s.jcur ∧
    s'.z = s.u' + b' s.jcur := by
  have hx : s'.x' = Function.update s.x' s.jcur s.u' := by
    dsimp only [stepMH] at h; split_ifs at h; cases h; rfl
  have hu : s'.u' = s.x' s.jcur := by
    dsimp only [stepMH] at h; split_ifs at h; cases h; rfl
  have hp : s'.jprev = s.jcur := by
    dsimp only [stepMH] at h; split_ifs at h; cases h; rfl
  refine ⟨hx, hu, hp, hp ▸ s'.hne.symm, ?_⟩
  rw [MHState.z, ← s'.hj_eq, hp, hx, Function.update_self]

private noncomputable def runMH {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (s₀ : MHState b' S W) :
    ℕ → { x1 : Fin (r + 1) → G //
          Function.Injective x1 ∧ Function.Injective (fun i ↦ x1 i + b' i) } ⊕
        MHState b' S W
  | 0 => .inr s₀
  | t + 1 =>
    match runMH s₀ t with
    | .inl win => .inl win
    | .inr s => stepMH s

private theorem exists_win_runMH {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    {b' : Fin (r + 1) → G} {S W : Finset G} (hWcard : W.card = r) (s₀ : MHState b' S W) :
    ∃ x1 : Fin (r + 1) → G, Function.Injective x1 ∧ Function.Injective (fun i ↦ x1 i + b' i) := by
  classical
  by_contra hno
  have hall : ∀ t : ℕ, ∃ s : MHState b' S W, runMH s₀ t = .inr s := by
    intro t
    cases hr : runMH s₀ t with
    | inl win => exact False.elim (hno ⟨win.1, win.2⟩)
    | inr s => exact ⟨s, rfl⟩
  let s : ℕ → MHState b' S W := fun t ↦ (hall t).choose
  have hrun : ∀ t : ℕ, runMH s₀ t = .inr (s t) := fun t ↦ (hall t).choose_spec
  have hstep : ∀ t : ℕ, stepMH (s t) = .inr (s (t + 1)) := by
    intro t
    have h1 := hrun (t + 1)
    simp only [runMH, hrun t] at h1
    exact h1
  have hmaps : Set.MapsTo (fun t ↦ (s t).z) (Finset.range (r + 1) : Set ℕ) (W : Set G) :=
    fun t _ ↦ (s t).z_mem
  have hlt : W.card < (Finset.range (r + 1)).card := by
    rw [hWcard, Finset.card_range]
    omega
  obtain ⟨a, _, b, _, hab, hzab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hex_rep : ∃ k : ℕ, ∃ m < k, (s k).z = (s m).z := by
    rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
    · exact ⟨b, a, hlt_ab, hzab.symm⟩
    · exact ⟨a, b, hgt_ab, hzab⟩
  let k : ℕ := Nat.find hex_rep
  have hk_spec : ∃ m < k, (s k).z = (s m).z := Nat.find_spec hex_rep
  have hk_min : ∀ k' < k, ∀ m' < k', (s k').z ≠ (s m').z := by
    intro k' hk' m' hm' heq
    exact Nat.find_min hex_rep hk' ⟨m', hm', heq⟩
  obtain ⟨m, hmk, hzk⟩ := hk_spec
  have huk : (s k).u' = (s m).u' := ((s k).u_eq_iff_z_eq (s m)).mpr hzk
  have hmk2 : m + 2 ≤ k := by
    by_contra hle
    have hkeq : k = m + 1 := by omega
    rw [hkeq] at hzk
    have hsp := stepMH_inr_spec (hstep m)
    rw [hsp.2.2.2.2] at hzk
    have hu_eq : (s m).u' = (s m).x' (s m).jcur := add_right_cancel hzk
    exact (s m).hu_not ⟨(s m).jcur, hu_eq.symm⟩
  have hpersist : ∀ t : ℕ, m + 1 ≤ t →
      (∀ i : ℕ, m + 1 ≤ i → i < t → (s i).jcur ≠ (s m).jcur) →
      (s t).x' (s m).jcur = (s m).u' := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro hne_all
      by_cases htm : t = m
      · rw [htm]
        have hsp := stepMH_inr_spec (hstep m)
        rw [hsp.1, Function.update_self]
      · have ht_ge : m + 1 ≤ t := by omega
        have hprev := ih ht_ge (fun i hi1 hi2 ↦ hne_all i hi1 (Nat.lt_succ_of_lt hi2))
        have ht_ne : (s t).jcur ≠ (s m).jcur := hne_all t ht_ge (Nat.lt_succ_self t)
        have hsp := stepMH_inr_spec (hstep t)
        rw [hsp.1, Function.update_of_ne ht_ne.symm, hprev]
  have hno_hit : ∀ t : ℕ, m + 1 ≤ t → t < k - 1 → (s t).jcur ≠ (s m).jcur := by
    by_contra hhit
    push Not at hhit
    have hex_t : ∃ t : ℕ, m + 1 ≤ t ∧ t < k - 1 ∧ (s t).jcur = (s m).jcur := hhit
    let t : ℕ := Nat.find hex_t
    obtain ⟨ht1, ht2, hteq⟩ := Nat.find_spec hex_t
    have hne_prev : ∀ i : ℕ, m + 1 ≤ i → i < t → (s i).jcur ≠ (s m).jcur := by
      intro i hi1 hi2 heq
      exact Nat.find_min hex_t hi2 ⟨hi1, lt_trans hi2 ht2, heq⟩
    have hx_t : (s t).x' (s m).jcur = (s m).u' := hpersist t ht1 hne_prev
    have hu_t1 : (s (t + 1)).u' = (s m).u' := by
      rw [(stepMH_inr_spec (hstep t)).2.1, hteq, hx_t]
    have hz_t1 : (s (t + 1)).z = (s m).z := ((s (t + 1)).u_eq_iff_z_eq (s m)).mp hu_t1
    exact hk_min (t + 1) (by omega) m (by omega) hz_t1
  have hx_km1 : (s (k - 1)).x' (s m).jcur = (s m).u' :=
    hpersist (k - 1) (by omega) hno_hit
  have hk_succ : k - 1 + 1 = k := by omega
  have hsp_km1 := stepMH_inr_spec (hstep (k - 1))
  rw [hk_succ] at hsp_km1
  have hj_km1 : (s (k - 1)).jcur = (s m).jcur := by
    apply (s (k - 1)).hinj_x
    rw [hx_km1, ← hsp_km1.2.1, huk]
  have hz_k_eq : (s k).z = (s (k - 1)).u' + b' (s m).jcur := by
    rw [hsp_km1.2.2.2.2, hj_km1]
  have hz_m_eq : (s m).z = (s (m + 1)).u' + b' (s m).jcur := by
    rw [MHState.z, ← (stepMH_inr_spec (hstep m)).2.1]
  have hu_km1_m1 : (s (k - 1)).u' = (s (m + 1)).u' := by
    apply add_right_cancel (b := b' (s m).jcur)
    rw [← hz_k_eq, ← hz_m_eq, hzk]
  have hz_km1_m1 : (s (k - 1)).z = (s (m + 1)).z :=
    ((s (k - 1)).u_eq_iff_z_eq (s (m + 1))).mp hu_km1_m1
  by_cases hlt_km : m + 1 < k - 1
  · exact hk_min (k - 1) (by omega) (m + 1) hlt_km hz_km1_m1
  · have heq_km : k - 1 = m + 1 := by omega
    rw [heq_km] at hj_km1
    exact (stepMH_inr_spec (hstep m)).2.2.2.1 hj_km1

private theorem injective_snoc {G : Type*} {r : ℕ} {f : Fin r → G} {a : G}
    (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    Function.Injective (Fin.snoc (α := fun _ ↦ G) f a) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (ha ⟨j', hij.symm⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (ha ⟨i', hij⟩)
  · simp only [Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (hf hij)

private theorem exists_missing_of_card_pred {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.card + 1 = Fintype.card G) :
    ∃ u : G, u ∉ A ∧ insert u A = Finset.univ := by
  have hdiff : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff
  have hu_not : u ∉ A := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
  refine ⟨u, hu_not, ?_⟩
  ext g
  simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
  by_cases hg : g ∈ A
  · exact Or.inr hg
  · left
    have hmem : g ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩
    exact Finset.mem_singleton.mp (hu_eq ▸ hmem)

private theorem marshallHall_partial {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (b : Fin m → G) (hm : m = Fintype.card G) (hsum : ∑ i : Fin m, b i = 0) :
    ∀ (r : ℕ) (hr : r ≤ m),
      ∃ x : Fin r → G, Function.Injective x ∧
        Function.Injective (fun i : Fin r ↦ x i + b (Fin.castLE hr i)) := by
  classical
  intro r
  induction r with
  | zero =>
    intro hr
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro hr
    obtain ⟨x, hx_inj, hy_inj⟩ := ih (Nat.le_of_succ_le hr)
    let b' : Fin (r + 1) → G := fun i ↦ b (Fin.castLE hr i)
    let y : Fin r → G := fun i ↦ x i + b' i.castSucc
    have hy_inj' : Function.Injective y := hy_inj
    let X₀ : Finset G := Finset.univ.image x
    let W : Finset G := Finset.univ.image y
    have hX₀_card : X₀.card = r := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have hW_card : W.card = r := by
      rw [Finset.card_image_of_injective _ hy_inj', Finset.card_univ, Fintype.card_fin]
    by_cases hlast : r + 1 = m
    · obtain ⟨u, hu_not, hu_ins⟩ :=
        exists_missing_of_card_pred X₀ (by omega)
      obtain ⟨v, hv_not, hv_ins⟩ :=
        exists_missing_of_card_pred W (by omega)
      have hsum_u : ∑ g : G, g = u + ∑ i : Fin r, x i := by
        rw [← hu_ins, Finset.sum_insert hu_not, Finset.sum_image (fun a _ b _ h ↦ hx_inj h)]
      have hsum_v : ∑ g : G, g = v + ∑ i : Fin r, y i := by
        rw [← hv_ins, Finset.sum_insert hv_not, Finset.sum_image (fun a _ b _ h ↦ hy_inj' h)]
      have hsum_b' : ∑ i : Fin (r + 1), b' i = 0 := by
        have hbij : Function.Bijective (Fin.castLE hr) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨Fin.castLE_injective hr, by rw [Fintype.card_fin, Fintype.card_fin, hlast]⟩
        rw [← hsum]
        exact Fintype.sum_bijective (Fin.castLE hr) hbij b' b (fun _ ↦ rfl)
      have hsum_b'_split : (∑ i : Fin r, b' i.castSucc) + b' (Fin.last r) = 0 := by
        simpa [Fin.sum_univ_castSucc] using hsum_b'
      have hv_eq_u : u + b' (Fin.last r) = v := by
        have h1 : u + ∑ i : Fin r, x i =
            v + ((∑ i : Fin r, x i) + ∑ i : Fin r, b' i.castSucc) := by
          rw [← hsum_u, hsum_v, Finset.sum_add_distrib]
        have h2 : u = v + ∑ i : Fin r, b' i.castSucc := by
          apply add_right_cancel (b := ∑ i : Fin r, x i)
          calc
            u + ∑ i : Fin r, x i = v + ((∑ i : Fin r, x i) + ∑ i : Fin r, b' i.castSucc) := h1
            _ = v + (∑ i : Fin r, b' i.castSucc) + ∑ i : Fin r, x i := by abel
        calc
          u + b' (Fin.last r) = v + ((∑ i : Fin r, b' i.castSucc) + b' (Fin.last r)) := by
            rw [h2]; abel
          _ = v + 0 := by rw [hsum_b'_split]
          _ = v := add_zero v
      have hu_not_rng : u ∉ Set.range x := fun ⟨i, hi⟩ ↦
        hu_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      have hv_not_rng : v ∉ Set.range y := fun ⟨i, hi⟩ ↦
        hv_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      refine ⟨Fin.snoc (α := fun _ ↦ G) x u, injective_snoc hx_inj hu_not_rng, ?_⟩
      have hfun :
          (fun i : Fin (r + 1) ↦ Fin.snoc (α := fun _ ↦ G) x u i + b' i) =
            Fin.snoc (α := fun _ ↦ G) y v := by
        ext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [hv_eq_u]
        · simp [y]
      rw [hfun]
      exact injective_snoc hy_inj' hv_not_rng
    · have hX_diff : 1 < (Finset.univ \ X₀).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hm, hX₀_card]
        omega
      obtain ⟨a₀, ha₀_mem, u₀, hu₀_mem, hau_ne⟩ := Finset.one_lt_card.mp hX_diff
      have ha₀_not : a₀ ∉ X₀ := (Finset.mem_sdiff.mp ha₀_mem).2
      have hu₀_not : u₀ ∉ X₀ := (Finset.mem_sdiff.mp hu₀_mem).2
      have ha₀_rng : a₀ ∉ Set.range x := fun ⟨i, hi⟩ ↦
        ha₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      let x₀ : Fin (r + 1) → G := Fin.snoc x a₀
      have hx₀_inj : Function.Injective x₀ := injective_snoc hx_inj ha₀_rng
      by_cases hcol : a₀ + b' (Fin.last r) ∈ W
      · obtain ⟨j₀, _, hj₀_eq⟩ := Finset.mem_image.mp hcol
        let S : Finset G := insert u₀ (Finset.univ.image x₀)
        have hu₀_rng : u₀ ∉ Set.range x₀ := by
          rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i hi
          · intro h; simp only [x₀, Fin.snoc_last] at h; exact hau_ne h
          · intro h
            simp only [x₀, Fin.snoc_castSucc] at h
            exact hu₀_not (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)
        have hW₀_img :
            (Finset.univ.erase (Fin.last r)).image (fun i ↦ x₀ i + b' i) = W := by
          ext g
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, W, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            exact ⟨i', by simp [x₀, y]⟩
          · rintro ⟨i', rfl⟩
            exact ⟨i'.castSucc, Fin.castSucc_ne_last i', by simp [x₀, y]⟩
        have hW₀_inj :
            (Finset.univ.erase (Fin.last r) : Set (Fin (r + 1))).InjOn (fun i ↦ x₀ i + b' i) := by
          intro i hi j hj hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
          simp only [x₀, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hy_inj' hij)
        let s₀ : MHState b' S W :=
          { x' := x₀
            u' := u₀
            jprev := Fin.last r
            jcur := j₀.castSucc
            hne := (Fin.castSucc_ne_last j₀).symm
            hinj_x := hx₀_inj
            hu_not := hu₀_rng
            hS := rfl
            hj_eq := by simp [x₀, ← hj₀_eq, y]
            hW_img := hW₀_img
            hW_inj := hW₀_inj }
        exact exists_win_runMH hW_card s₀
      · have hnot_rng : a₀ + b' (Fin.last r) ∉ Set.range y := fun ⟨i, hi⟩ ↦
          hcol (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        refine ⟨x₀, hx₀_inj, ?_⟩
        have hfun : (fun i : Fin (r + 1) ↦ x₀ i + b' i) = Fin.snoc y (a₀ + b' (Fin.last r)) := by
          ext i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [x₀, y]
        rw [hfun]
        exact injective_snoc hy_inj' hnot_rng

/-- **Marshall Hall's theorem (1952)**: for any finite abelian group $G$ of order $m$ and any
family $b : \mathrm{Fin}\, m \to G$ with $\sum_i b_i = 0$, there exists a bijection
$x : \mathrm{Fin}\, m \to G$ such that $i \mapsto x_i + b_i$ is also a bijection. -/
theorem marshallHall_zeroSum {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}
    (b : Fin m → G) (hm : m = Fintype.card G) (hsum : ∑ i : Fin m, b i = 0) :
    ∃ x : Fin m → G, Function.Bijective x ∧ Function.Bijective (fun i ↦ x i + b i) := by
  classical
  obtain ⟨x, hx, hy⟩ := marshallHall_partial b hm hsum m le_rfl
  have hcard : Fintype.card (Fin m) = Fintype.card G := by rw [Fintype.card_fin, hm]
  exact ⟨x,
    (Fintype.bijective_iff_injective_and_card x).mpr ⟨hx, hcard⟩,
    (Fintype.bijective_iff_injective_and_card (fun i ↦ x i + b i)).mpr ⟨hy, hcard⟩⟩

/-! ### 2. Unit Subset-Sum Surjectivity in `ZMod n` -/

private theorem card_union_image_add_unit {n : ℕ} [NeZero n] (A : Finset (ZMod n))
    (hA : A.Nonempty) {u : ZMod n} (hu : IsUnit u) :
    min n (A.card + 1) ≤ (A ∪ A.image (· + u)).card := by
  by_cases hfull : A = Finset.univ
  · subst hfull
    have hle : (Finset.univ : Finset (ZMod n)).card ≤
        (Finset.univ ∪ (Finset.univ : Finset (ZMod n)).image (· + u)).card :=
      Finset.card_le_card Finset.subset_union_left
    rw [Finset.card_univ, ZMod.card n] at hle
    exact le_trans (min_le_left _ _) hle
  · have hex : ∃ x ∈ A, x + u ∉ A := by
      by_contra hclosed
      push Not at hclosed
      obtain ⟨x₀, hx₀⟩ := hA
      have hstep : ∀ t : ℕ, x₀ + (t : ZMod n) * u ∈ A := by
        intro t
        induction t with
        | zero => simpa using hx₀
        | succ t ih =>
          have h1 : x₀ + ((t + 1 : ℕ) : ZMod n) * u = (x₀ + (t : ZMod n) * u) + u := by
            push_cast
            ring
          rw [h1]
          exact hclosed _ ih
      apply hfull
      ext y
      simp only [Finset.mem_univ, iff_true]
      let v : (ZMod n)ˣ := hu.unit
      let z : ZMod n := (y - x₀) * (v⁻¹ : (ZMod n)ˣ)
      have hz_eq : x₀ + (z.val : ZMod n) * u = y := by
        rw [ZMod.natCast_zmod_val, ← hu.unit_spec]
        calc
          x₀ + z * (v : ZMod n) = x₀ + (y - x₀) * (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * v) := by
            simp only [z]; ring
          _ = x₀ + (y - x₀) * 1 := by rw [Units.inv_mul]
          _ = y := by ring
      rw [← hz_eq]
      exact hstep z.val
    obtain ⟨x, hxA, hxu_not⟩ := hex
    have hsub : insert (x + u) A ⊆ A ∪ A.image (· + u) := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgA
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)
      · exact Finset.mem_union_left _ hgA
    have hcard : A.card + 1 ≤ (A ∪ A.image (· + u)).card := by
      rw [← Finset.card_insert_of_notMem hxu_not]
      exact Finset.card_le_card hsub
    exact le_trans (min_le_right _ _) hcard

private def subsetSums {n : ℕ} (a : Fin n → ZMod n) (m : ℕ) (hm : m ≤ n) : Finset (ZMod n) :=
  Finset.univ.image fun δ : Fin m → Bool ↦
    ∑ i : Fin m, if δ i then a (Fin.castLE hm i) else 0

private theorem subsetSums_zero {n : ℕ} (a : Fin n → ZMod n) :
    subsetSums a 0 (Nat.zero_le n) = {0} := by
  ext g
  simp [subsetSums]

private theorem subsetSums_succ {n : ℕ} (a : Fin n → ZMod n) {m : ℕ} (hm : m + 1 ≤ n) :
    subsetSums a (m + 1) hm =
      subsetSums a m (Nat.le_of_succ_le hm) ∪
        (subsetSums a m (Nat.le_of_succ_le hm)).image (· + a ⟨m, hm⟩) := by
  ext g
  simp only [subsetSums, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨δ, rfl⟩
    rw [Fin.sum_univ_castSucc]
    have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := rfl
    rw [hlast]
    cases hδ : δ (Fin.last m)
    · left
      refine ⟨fun i ↦ δ i.castSucc, ?_⟩
      simp
    · right
      refine ⟨∑ i : Fin m, if δ i.castSucc then a (Fin.castLE (Nat.le_of_succ_le hm) i) else 0,
        ⟨fun i ↦ δ i.castSucc, rfl⟩, ?_⟩
      simp
  · rintro (⟨δ, rfl⟩ | ⟨_, ⟨δ, rfl⟩, rfl⟩)
    · refine ⟨Fin.snoc δ false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp
    · refine ⟨Fin.snoc δ true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := rfl
      simp [hlast]

private theorem card_subsetSums_ge {n : ℕ} [NeZero n] (a : Fin n → ZMod n)
    (ha : ∀ i, IsUnit (a i)) :
    ∀ (m : ℕ) (hm : m ≤ n), min n (m + 1) ≤ (subsetSums a m hm).card := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [subsetSums_zero, Finset.card_singleton]
    exact min_le_right _ _
  | succ m ih =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hih := ih hm'
    have hne : (subsetSums a m hm').Nonempty := by
      have hpos : 0 < (subsetSums a m hm').card := by
        have hn : 0 < n := NeZero.pos n
        omega
      exact Finset.card_pos.mp hpos
    rw [subsetSums_succ a hm]
    have hstep := card_union_image_add_unit (subsetSums a m hm') hne (ha ⟨m, hm⟩)
    omega

/-- In $\mathbb{Z}/n\mathbb{Z}$ ($n > 0$), the $\{0, 1\}$-subset sums of any $n$ units cover all
of $\mathbb{Z}/n\mathbb{Z}$. -/
theorem exists_bool_subsetSum_zmod {n : ℕ} (hn : 0 < n) (a : Fin n → ZMod n)
    (ha : ∀ i, IsUnit (a i)) (c : ZMod n) :
    ∃ δ : Fin n → Bool, (∑ i : Fin n, if δ i then a i else 0) = c := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcard : n ≤ (subsetSums a n le_rfl).card := by
    have h := card_subsetSums_ge a ha n le_rfl
    omega
  have huniv : subsetSums a n le_rfl = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (subsetSums a n le_rfl).card ≤ n := by
      simpa [ZMod.card n] using Finset.card_le_univ (subsetSums a n le_rfl)
    rw [ZMod.card n]
    omega
  have hmem : c ∈ subsetSums a n le_rfl := huniv ▸ Finset.mem_univ c
  rcases Finset.mem_image.mp hmem with ⟨δ, _, hδ⟩
  exact ⟨δ, by simpa using hδ⟩

/-- For any $n > 0$ and integers $d_i$ coprime to $2n$, writing $k_i = (d_i - 1)/2$, there exists
$\delta : \mathrm{Fin}\, n \to \mathrm{Bool}$ such that
$\sum_i (k_i - \delta_i d_i) = 0$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem exists_bool_zeroSum_of_coprime {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, Nat.Coprime (d i) (2 * n)) :
    ∃ δ : Fin n → Bool,
      ∑ i : Fin n, ((((d i - 1) / 2 : ℕ) : ZMod n) - if δ i then (d i : ZMod n) else 0) = 0 := by
  have ha : ∀ i : Fin n, IsUnit (d i : ZMod n) := fun i ↦
    (ZMod.isUnit_iff_coprime (d i) n).mpr (hd i).coprime_mul_left_right
  obtain ⟨δ, hδ⟩ :=
    exists_bool_subsetSum_zmod hn (fun i ↦ (d i : ZMod n)) ha
      (∑ i : Fin n, (((d i - 1) / 2 : ℕ) : ZMod n))
  refine ⟨δ, ?_⟩
  rw [Finset.sum_sub_distrib, hδ, sub_self]

/-! ### 3. Kohen–Sadofschi Costa Theorem -/

private theorem mul_two_zmod_eq_of_zmod_eq {n : ℕ} {a c : ℤ}
    (h : (a : ZMod n) = (c : ZMod n)) :
    ((2 * a : ℤ) : ZMod (2 * n)) = ((2 * c : ℤ) : ZMod (2 * n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  have hmul : (2 : ℤ) * (n : ℤ) ∣ (2 : ℤ) * (c - a) := mul_dvd_mul_left 2 h
  simpa [Nat.cast_mul, mul_sub] using hmul

private theorem two_mul_div_two_add_one_of_coprime_two {d : ℕ} (hd : Nat.Coprime d 2) :
    2 * ((d - 1) / 2) + 1 = d := by
  have hodd : d % 2 = 1 := by
    have hnot : ¬ 2 ∣ d := fun h2 ↦ by
      have h1 : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd h2 dvd_rfl
      rw [hd.gcd_eq_one] at h1
      omega
    omega
  omega

/-- **Kohen–Sadofschi Costa theorem (disjoint-pair form)**: for any $n \in \mathbb{N}$ and any
family $d : \mathrm{Fin}\, n \to \mathbb{N}$ of integers in $[1, n]$ coprime with $2n$, there
exist pairwise-disjoint vertex pairs $(u_i, w_i)$ in `Fin (2 * n)` with circular distances
$d_i$. -/
theorem exists_disjointPairs_of_coprime (n : ℕ) (d : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ n ∧ Nat.Coprime (d i) (2 * n)) :
    ∃ u w : Fin n → Fin (2 * n),
      Function.Injective (Sum.elim u w) ∧ ∀ i, circDist (u i) (w i) = d i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
    rintro (i | i) <;> exact Fin.elim0 i
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let k : Fin n → ℕ := fun i ↦ (d i - 1) / 2
    have hdk : ∀ i, 2 * k i + 1 = d i := fun i ↦
      two_mul_div_two_add_one_of_coprime_two (hd i).2.2.coprime_mul_right_right
    obtain ⟨δ, hδ⟩ := exists_bool_zeroSum_of_coprime hn d (fun i ↦ (hd i).2.2)
    let b : Fin n → ZMod n := fun i ↦ (k i : ZMod n) - if δ i then (d i : ZMod n) else 0
    obtain ⟨x, hx_bij, hy_bij⟩ := marshallHall_zeroSum b (ZMod.card n).symm hδ
    let y : Fin n → ZMod n := fun i ↦ x i + b i
    let u : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * (x i).val, by have := (x i).val_lt; omega⟩
    let w : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * (y i).val + 1, by have := (y i).val_lt; omega⟩
    refine ⟨u, w, ?_, ?_⟩
    · rintro (i | i) (j | j) hij
      · have hv := congrArg Fin.val hij
        dsimp only [Sum.elim_inl, u] at hv
        exact congrArg Sum.inl (hx_bij.1 (ZMod.val_injective n (by omega)))
      · have hv := congrArg Fin.val hij
        dsimp only [Sum.elim_inl, Sum.elim_inr, u, w] at hv
        omega
      · have hv := congrArg Fin.val hij
        dsimp only [Sum.elim_inl, Sum.elim_inr, u, w] at hv
        omega
      · have hval : (y i).val = (y j).val := by
          have hv := congrArg Fin.val hij
          dsimp only [Sum.elim_inr, w] at hv
          omega
        exact congrArg Sum.inr (hy_bij.1 (ZMod.val_injective n hval))
    · intro i
      rw [circDist_eq_iff_zmod_sub _ _ (by have := (hd i).2.1; omega)]
      have hyx : y i - x i = b i := add_sub_cancel_left (x i) (b i)
      have hdk' : 2 * (k i : ZMod (2 * n)) + 1 = (d i : ZMod (2 * n)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (2 * n))) (hdk i)
      let c : ℤ := (k i : ℤ) - if δ i then (d i : ℤ) else 0
      have hmod : ((((y i).val : ℤ) - ((x i).val : ℤ) : ℤ) : ZMod n) = (c : ZMod n) := by
        cases hδi : δ i <;>
        · simp only [c, hδi, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
            Int.cast_zero, ZMod.natCast_zmod_val, hyx, b]
      have hlift := mul_two_zmod_eq_of_zmod_eq hmod
      push_cast at hlift
      simp only [w, u, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      cases hδi : δ i
      · right
        simp only [c, hδi, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, sub_zero] at hlift
        calc
          2 * ((y i).val : ZMod (2 * n)) + 1 - 2 * ((x i).val : ZMod (2 * n))
              = 2 * (((y i).val : ZMod (2 * n)) - ((x i).val : ZMod (2 * n))) + 1 := by ring
          _ = 2 * (k i : ZMod (2 * n)) + 1 := by rw [hlift]
          _ = (d i : ZMod (2 * n)) := hdk'
      · left
        simp only [c, hδi, ↓reduceIte, Int.cast_sub, Int.cast_natCast] at hlift
        calc
          2 * ((x i).val : ZMod (2 * n)) - (2 * ((y i).val : ZMod (2 * n)) + 1)
              = -(2 * (((y i).val : ZMod (2 * n)) - ((x i).val : ZMod (2 * n)))) - 1 := by ring
          _ = -(2 * ((k i : ZMod (2 * n)) - (d i : ZMod (2 * n)))) - 1 := by rw [hlift]
          _ = 2 * (d i : ZMod (2 * n)) - (2 * (k i : ZMod (2 * n)) + 1) := by ring
          _ = (d i : ZMod (2 * n)) := by rw [hdk']; ring

private theorem exists_tuple_of_multiset :
    ∀ (n : ℕ) (L : Multiset ℕ), L.card = n →
      ∃ d : Fin n → ℕ, (Finset.univ : Finset (Fin n)).val.map d = L
  | 0, L, hcard => by
    rw [Multiset.card_eq_zero.mp hcard]
    exact ⟨Fin.elim0, rfl⟩
  | n + 1, L, hcard => by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < L.card)
    obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.card_cons, Nat.add_right_cancel_iff] at hcard
    obtain ⟨d', hd'⟩ := exists_tuple_of_multiset n L' hcard
    refine ⟨Fin.cons a d', ?_⟩
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Fin.cons_zero, Finset.map_val,
      Multiset.map_map]
    exact congrArg (a ::ₘ ·) hd'

/-- **Kohen–Sadofschi Costa theorem**: for any $n \in \mathbb{N}$ and any multiset $L$ of $n$
integers in $[1, n]$ coprime with $2n$, there exists a perfect matching $F$ of $K_{2n}$ such that
$\ell(F) = L$. -/
theorem exists_isPerfectMatching_of_coprime (n : ℕ) (L : Multiset ℕ) (hcard : L.card = n)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n ∧ Nat.Coprime x (2 * n)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L := by
  obtain ⟨d, hd_eq⟩ := exists_tuple_of_multiset n L hcard
  have hd : ∀ i : Fin n, 1 ≤ d i ∧ d i ≤ n ∧ Nat.Coprime (d i) (2 * n) := fun i ↦
    hL (d i) (hd_eq ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩)
  obtain ⟨u, w, hinj, hdist⟩ := exists_disjointPairs_of_coprime n d hd
  refine ⟨subgraphOfDisjointPairs u w hinj,
    isPerfectMatching_subgraphOfDisjointPairs u w hinj (Fintype.card_fin n), ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs, ← hd_eq]
  exact Multiset.map_congr rfl fun i _ ↦ hdist i

end Papers.arxiv_2308_16553
