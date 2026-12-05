module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.SymplecticCounting

import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NormNum

/-!
# Executable $\mathbb{F}_2$ Linear Algebra for Algorithm 1 (`arXiv:2308.07014`)

This module implements and verifies the two classical $\mathbb{F}_2$ linear-algebra subroutines used
in Algorithm 1 (`Algorithm:I`, `main.tex:546, 566, 610-615`):

1. **Nullspace update (`homKernelBasis`, `affineKernelBasis`)**: computes a linearly independent
   basis of all solutions `(a, σ)` to the affine binary linear system `B a = σ · 1^m` in
   $O(m k^2)$ operations by iteratively intersecting with hyperplanes.
2. **Incremental symplectic echelon basis (`SympBasisState`)**: maintains a maximal linearly
   independent set of candidate Pauli operators modulo phases in $O(n^2)$ operations per candidate.

## Main definitions

* `Papers.arxiv_2308_07014.dotZ2`: binary inner product over `ZMod 2`.
* `Papers.arxiv_2308_07014.homKernelBasis`: executable homogeneous nullspace basis over `ZMod 2`.
* `Papers.arxiv_2308_07014.affineKernelBasis`: executable affine kernel basis for
  `∑ j, B i j * a j = σ`.
* `Papers.arxiv_2308_07014.SympBasisState`: incremental symplectic echelon basis for Pauli
  operators.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding
open scoped BigOperators

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by revert a b; decide

/-! ### 1. Iterative hyperplane intersection (nullspace update) over `ZMod 2` -/

/-- Binary dot product $\sum_{j=0}^{k-1} r_j v_j$ over `ZMod 2`. -/
def dotZ2 {k : ℕ} (r v : Fin k → ZMod 2) : ZMod 2 :=
  ∑ j : Fin k, r j * v j

theorem dotZ2_zero {k : ℕ} (r : Fin k → ZMod 2) : dotZ2 r 0 = 0 := by
  simp [dotZ2]

theorem dotZ2_add {k : ℕ} (r u v : Fin k → ZMod 2) :
    dotZ2 r (u + v) = dotZ2 r u + dotZ2 r v := by
  simp only [dotZ2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotZ2_smul {k : ℕ} (r : Fin k → ZMod 2) (c : ZMod 2) (v : Fin k → ZMod 2) :
    dotZ2 r (c • v) = c * dotZ2 r v := by
  simp only [dotZ2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private def extractPivot {k : ℕ} (r : Fin k → ZMod 2) :
    List (Fin k → ZMod 2) → Option ((Fin k → ZMod 2) × List (Fin k → ZMod 2))
  | [] => none
  | v :: vs =>
      if dotZ2 r v ≠ 0 then some (v, vs)
      else match extractPivot r vs with
        | none => none
        | some (p, rest) => some (p, v :: rest)

private lemma extractPivot_none {k : ℕ} {r : Fin k → ZMod 2} {K : List (Fin k → ZMod 2)}
    (h : extractPivot r K = none) : ∀ v ∈ K, dotZ2 r v = 0 := by
  induction K with
  | nil => intro v hv; simp at hv
  | cons v vs ih =>
      simp only [extractPivot] at h
      by_cases hv : dotZ2 r v ≠ 0
      · simp [hv] at h
      · simp only [hv, ↓reduceIte] at h
        cases hrec : extractPivot r vs with
        | none =>
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact not_not.mp hv
            · exact ih hrec w hw
        | some pr =>
            rw [hrec] at h; simp at h

private lemma extractPivot_some {k : ℕ} {r : Fin k → ZMod 2} {K : List (Fin k → ZMod 2)}
    {p : Fin k → ZMod 2} {rest : List (Fin k → ZMod 2)}
    (h : extractPivot r K = some (p, rest)) :
    dotZ2 r p = 1 ∧ K.Perm (p :: rest) := by
  induction K generalizing rest with
  | nil => simp [extractPivot] at h
  | cons v vs ih =>
      simp only [extractPivot] at h
      split_ifs at h with hv
      · injection h with hpair
        injection hpair with hp hrest
        subst hp; subst hrest
        exact ⟨(zmod2_cases (dotZ2 r v)).resolve_left hv, List.Perm.refl _⟩
      · cases hrec : extractPivot r vs with
        | none => rw [hrec] at h; simp at h
        | some pr =>
            rw [hrec] at h
            injection h with hpair
            injection hpair with hp hrest
            subst hp; subst hrest
            obtain ⟨hp1, hperm⟩ := ih hrec
            refine ⟨hp1, (List.Perm.cons v hperm).trans (List.Perm.swap pr.1 v pr.2)⟩

/-- Update a basis `K` of a subspace of `Fin k → ZMod 2` to a basis of its intersection with
`{v | dotZ2 r v = 0}`. -/
def kernelStep {k : ℕ} (r : Fin k → ZMod 2) (K : List (Fin k → ZMod 2)) :
    List (Fin k → ZMod 2) :=
  match extractPivot r K with
  | none => K
  | some (p, rest) => rest.map fun v ↦ if dotZ2 r v = 0 then v else v + p

theorem kernelStep_length_le {k : ℕ} (r : Fin k → ZMod 2) (K : List (Fin k → ZMod 2)) :
    (kernelStep r K).length ≤ K.length := by
  unfold kernelStep
  cases h : extractPivot r K with
  | none => exact le_rfl
  | some pr =>
      obtain ⟨_, hperm⟩ := extractPivot_some h
      have hlen := hperm.length_eq
      simp only [List.length_map, List.length_cons] at hlen ⊢
      omega

private lemma linearIndependent_of_perm {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    {L₁ L₂ : List α} (hperm : L₁.Perm L₂)
    (h1 : LinearIndependent (ZMod 2) L₁.get) :
    LinearIndependent (ZMod 2) L₂.get := by
  induction hperm with
  | nil => exact h1
  | @cons x l₁ l₂ _ ih =>
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro c hc
      have hsum1 : ∀ (L : List α) (g : Fin (x :: L).length → ZMod 2),
          (∑ i : Fin (x :: L).length, g i • (x :: L).get i) =
            g ⟨0, by simp⟩ • x + ∑ i : Fin L.length, g i.succ • L.get i := fun L g ↦ by
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum1] at hc
      have hind_l1 : LinearIndependent (ZMod 2) l₁.get := by
        rw [Fintype.linearIndependent_iff]
        intro d hd
        let d' : Fin (x :: l₁).length → ZMod 2 := Fin.cases 0 d
        have hd' : ∑ i : Fin (x :: l₁).length, d' i • (x :: l₁).get i = 0 := by
          rw [hsum1]; simpa [d'] using hd
        intro i; simpa [d'] using h1 d' hd' i.succ
      have hind_l2 := ih hind_l1
      have hx_not_l1 : x ∉ Submodule.span (ZMod 2) {v | v ∈ l₁} := by
        intro hx
        have hx' : x ∈ Submodule.span (ZMod 2) (Set.range l₁.get) := by
          refine Submodule.span_mono ?_ hx
          intro v hv; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv; exact ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        rcases hx' with ⟨d, hd⟩
        let d' : Fin (x :: l₁).length → ZMod 2 := Fin.cases 1 d
        have hd' : ∑ i : Fin (x :: l₁).length, d' i • (x :: l₁).get i = 0 := by
          rw [hsum1]
          have h0 : d' ⟨0, by simp⟩ = 1 := rfl
          rw [h0, one_smul]
          simp only [d', Fin.cases_succ, hd]
          have h2x : x + x = (1 + 1 : ZMod 2) • x := by rw [add_smul, one_smul]
          rw [h2x, zmod2_add_self, zero_smul]
        have h0 := h1 d' hd' ⟨0, by simp⟩
        simp [d'] at h0
      have hx_not_l2 : x ∉ Submodule.span (ZMod 2) {v | v ∈ l₂} := by
        have hset : {v | v ∈ l₂} = {v | v ∈ l₁} := by
          ext v; exact ‹l₁.Perm l₂›.mem_iff.symm
        rwa [hset]
      have hc0 : c ⟨0, by simp⟩ = 0 := by
        by_contra hne
        have h1c : c ⟨0, by simp⟩ = 1 := (zmod2_cases _).resolve_left hne
        rw [h1c, one_smul] at hc
        have hxeq : x = -(∑ i : Fin l₂.length, c i.succ • l₂.get i) :=
          eq_neg_of_add_eq_zero_left hc
        apply hx_not_l2
        rw [hxeq]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (List.get_mem l₂ i)))
      rw [hc0, zero_smul, zero_add] at hc
      have hrest := Fintype.linearIndependent_iff.mp hind_l2 (fun i ↦ c i.succ) hc
      intro i
      exact Fin.cases hc0 hrest i
  | @swap x y l =>
      let e : Equiv.Perm (Fin (y :: x :: l).length) :=
        Equiv.swap (0 : Fin (y :: x :: l).length) (1 : Fin (y :: x :: l).length)
      have hfn : (x :: y :: l).get = (y :: x :: l).get ∘ e := by
        funext i
        refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
        · simp [e, List.get_eq_getElem]
        · simp [e, List.get_eq_getElem]
        · have hne0 : (k.succ.succ : Fin (y :: x :: l).length) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne1 : (k.succ.succ : Fin (y :: x :: l).length) ≠ 1 := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [e, Equiv.swap_apply_of_ne_of_ne hne0 hne1, List.get_eq_getElem]
      rw [hfn]
      exact h1.comp e e.injective
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h1)

theorem kernelStep_linearIndependent {k : ℕ} (r : Fin k → ZMod 2) {K : List (Fin k → ZMod 2)}
    (hind : LinearIndependent (ZMod 2) K.get) :
    LinearIndependent (ZMod 2) (kernelStep r K).get := by
  unfold kernelStep
  cases h : extractPivot r K with
  | none => exact hind
  | some pr =>
      rcases pr with ⟨p, rest⟩
      obtain ⟨_, hperm⟩ := extractPivot_some h
      have hind' : LinearIndependent (ZMod 2) (p :: rest).get :=
        linearIndependent_of_perm hperm hind
      rw [Fintype.linearIndependent_iff] at hind' ⊢
      intro c hc
      let f : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun v ↦ if dotZ2 r v = 0 then v else v + p
      have hsum_eq :
          (∑ i : Fin (rest.map f).length, c i • (rest.map f).get i) =
            (∑ i : Fin rest.length,
              (if dotZ2 r (rest.get i) = 0 then (0 : ZMod 2) else c (i.cast (by simp))) • p) +
            ∑ i : Fin rest.length, c (i.cast (by simp)) • rest.get i := by
        have h1 : (∑ i : Fin (rest.map f).length, c i • (rest.map f).get i) =
            ∑ i : Fin rest.length, c (i.cast (by simp)) • f (rest.get i) := by
          refine Fintype.sum_equiv (finCongr (List.length_map f)) _ _ fun i ↦ ?_
          have hget : (rest.map f).get i = f (rest.get (finCongr (List.length_map f) i)) := by
            simp [List.get_eq_getElem]
          rw [hget]
          congr 2
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f]
        split_ifs
        · simp
        · rw [smul_add, add_comm]
      rw [hsum_eq, ← Finset.sum_smul] at hc
      let c' : Fin (p :: rest).length → ZMod 2 :=
        Fin.cases (∑ i : Fin rest.length,
            if dotZ2 r (rest.get i) = 0 then (0 : ZMod 2) else c (i.cast (by simp)))
          (fun i ↦ c (i.cast (by simp)))
      have hc'_sum : ∑ i : Fin (p :: rest).length, c' i • (p :: rest).get i = 0 := by
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simpa [c'] using hc
      have hc'_zero := hind' c' hc'_sum
      intro i
      have hi := hc'_zero (Fin.succ (i.cast (by simp)))
      simpa [c'] using hi

theorem kernelStep_mem_span_iff {k : ℕ} (r : Fin k → ZMod 2) (K : List (Fin k → ZMod 2))
    (v : Fin k → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {x | x ∈ kernelStep r K} ↔
      v ∈ Submodule.span (ZMod 2) {x | x ∈ K} ∧ dotZ2 r v = 0 := by
  have hdot_of_mem : ∀ (L : List (Fin k → ZMod 2)), (∀ w ∈ L, dotZ2 r w = 0) →
      ∀ u ∈ Submodule.span (ZMod 2) {x | x ∈ L}, dotZ2 r u = 0 := by
    intro L hL u hu
    refine Submodule.span_induction (fun x hx ↦ hL x hx) (dotZ2_zero r)
      (fun x y _ _ hx hy ↦ by rw [dotZ2_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [dotZ2_smul, hx, mul_zero]) hu
  unfold kernelStep
  cases h : extractPivot r K with
  | none =>
      have hall := extractPivot_none h
      exact ⟨fun hv ↦ ⟨hv, hdot_of_mem K hall v hv⟩, fun hv ↦ hv.1⟩
  | some pr =>
      rcases pr with ⟨p, rest⟩
      obtain ⟨hp1, hperm⟩ := extractPivot_some h
      have hsetK : {x | x ∈ K} = {x | x ∈ p :: rest} := by
        ext x; exact hperm.mem_iff
      rw [hsetK]
      let f : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun w ↦ if dotZ2 r w = 0 then w else w + p
      have hf_dot : ∀ w ∈ rest.map f, dotZ2 r w = 0 := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
        dsimp only [f]
        split_ifs with hu
        · exact hu
        · have hu1 : dotZ2 r u = 1 := (zmod2_cases _).resolve_left hu
          rw [dotZ2_add, hu1, hp1, zmod2_add_self]
      have hf_sub : Submodule.span (ZMod 2) {x | x ∈ rest.map f} ≤
          Submodule.span (ZMod 2) {x | x ∈ p :: rest} := by
        rw [Submodule.span_le]
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        have hp_mem : p ∈ Submodule.span (ZMod 2) {x | x ∈ p :: rest} :=
          Submodule.subset_span (List.mem_cons_self)
        have hu_mem : u ∈ Submodule.span (ZMod 2) {x | x ∈ p :: rest} :=
          Submodule.subset_span (List.mem_cons_of_mem p hu)
        dsimp only [f]
        split_ifs
        · exact hu_mem
        · exact Submodule.add_mem _ hu_mem hp_mem
      constructor
      · intro hv
        exact ⟨hf_sub hv, hdot_of_mem (rest.map f) hf_dot v hv⟩
      · rintro ⟨hv_span, hv_dot⟩
        have hdecomp : ∀ u ∈ Submodule.span (ZMod 2) {x | x ∈ p :: rest},
            ∃ c : ZMod 2, u - c • p ∈ Submodule.span (ZMod 2) {x | x ∈ rest.map f} := by
          intro u hu
          refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hu
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨1, by simp⟩
            · by_cases hrx : dotZ2 r x = 0
              · refine ⟨0, ?_⟩
                simp only [zero_smul, sub_zero]
                exact Submodule.subset_span (List.mem_map.mpr ⟨x, hx, by simp [f, hrx]⟩)
              · refine ⟨1, ?_⟩
                have hmem : x + p ∈ Submodule.span (ZMod 2) {x | x ∈ rest.map f} :=
                  Submodule.subset_span (List.mem_map.mpr ⟨x, hx, by simp [f, hrx]⟩)
                have hsub : x - (1 : ZMod 2) • p = x + p := by
                  funext j; simp only [Pi.sub_apply, Pi.add_apply, one_smul]
                  exact zmod2_sub_eq_add (x j) (p j)
                rwa [hsub]
          · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
            refine ⟨cx + cy, ?_⟩
            have heq : x + y - (cx + cy) • p = (x - cx • p) + (y - cy • p) := by
              rw [add_smul]; abel
            rw [heq]
            exact Submodule.add_mem _ hcx hcy
          · rintro a x _ ⟨cx, hcx⟩
            refine ⟨a * cx, ?_⟩
            have heq : a • x - (a * cx) • p = a • (x - cx • p) := by
              rw [smul_sub, mul_smul]
            rw [heq]
            exact Submodule.smul_mem _ a hcx
        obtain ⟨c, hc⟩ := hdecomp v hv_span
        have hdot_sub : dotZ2 r (v - c • p) = 0 := hdot_of_mem (rest.map f) hf_dot _ hc
        have hsub_eq : v - c • p = v + c • p := by
          funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact zmod2_sub_eq_add (v j) (c * p j)
        rw [hsub_eq, dotZ2_add, hv_dot, zero_add, dotZ2_smul, hp1, mul_one] at hdot_sub
        simpa [hdot_sub] using hc

/-- Executable basis of the homogeneous nullspace `{v : Fin k → ZMod 2 | ∀ i, dotZ2 (M i) v = 0}`.
-/
def homKernelBasis {m k : ℕ} (M : Fin m → Fin k → ZMod 2) : List (Fin k → ZMod 2) :=
  (List.finRange m).foldl (fun K i ↦ kernelStep (M i) K)
    (List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2))

private lemma standardBasis_linearIndependent (k : ℕ) :
    LinearIndependent (ZMod 2) (List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2)).get := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let ik : Fin k := ⟨i.1, by simpa using i.2⟩
  have hi := congrFun hc ik
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · have hget : (List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2)).get i =
        Pi.single ik (1 : ZMod 2) := by
      simp [List.get_eq_getElem, ik]
    rw [hget, Pi.single_eq_same, mul_one] at hi
    exact hi
  · intro j _ hji
    let jk : Fin k := ⟨j.1, by simpa using j.2⟩
    have hget : (List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2)).get j =
        Pi.single jk (1 : ZMod 2) := by
      simp [List.get_eq_getElem, jk]
    have hne : ik ≠ jk := fun h ↦ hji (Fin.ext (by simpa [ik, jk] using congrArg Fin.val h)).symm
    rw [hget, Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma foldl_kernelStep_props {k : ℕ} {α : Type*} (r : α → Fin k → ZMod 2)
    (L : List α) (K₀ : List (Fin k → ZMod 2))
    (hind₀ : LinearIndependent (ZMod 2) K₀.get) :
    let K := L.foldl (fun acc a ↦ kernelStep (r a) acc) K₀
    K.length ≤ K₀.length ∧
      LinearIndependent (ZMod 2) K.get ∧
      ∀ v : Fin k → ZMod 2,
        v ∈ Submodule.span (ZMod 2) {x | x ∈ K} ↔
          v ∈ Submodule.span (ZMod 2) {x | x ∈ K₀} ∧ ∀ a ∈ L, dotZ2 (r a) v = 0 := by
  induction L generalizing K₀ with
  | nil =>
      refine ⟨le_rfl, hind₀, fun v ↦ by simp⟩
  | cons a L ih =>
      simp only [List.foldl_cons]
      have hlen1 := kernelStep_length_le (r a) K₀
      have hind1 := kernelStep_linearIndependent (r a) hind₀
      obtain ⟨hlen2, hind2, hspan2⟩ := ih (kernelStep (r a) K₀) hind1
      refine ⟨hlen2.trans hlen1, hind2, fun v ↦ ?_⟩
      rw [hspan2 v, kernelStep_mem_span_iff]
      simp [and_assoc]

theorem homKernelBasis_length_le {m k : ℕ} (M : Fin m → Fin k → ZMod 2) :
    (homKernelBasis M).length ≤ k := by
  have h := (foldl_kernelStep_props M (List.finRange m) _ (standardBasis_linearIndependent k)).1
  simpa [homKernelBasis] using h

theorem homKernelBasis_linearIndependent {m k : ℕ} (M : Fin m → Fin k → ZMod 2) :
    LinearIndependent (ZMod 2) (homKernelBasis M).get :=
  (foldl_kernelStep_props M (List.finRange m) _ (standardBasis_linearIndependent k)).2.1

theorem homKernelBasis_mem_span_iff {m k : ℕ} (M : Fin m → Fin k → ZMod 2)
    (v : Fin k → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {x | x ∈ homKernelBasis M} ↔
      ∀ i : Fin m, dotZ2 (M i) v = 0 := by
  have htop : v ∈ Submodule.span (ZMod 2)
      {x | x ∈ List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2)} := by
    have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ZMod 2) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Pi.single_eq_of_ne (Ne.symm hlj)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hv]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have h := (foldl_kernelStep_props M (List.finRange m) _
    (standardBasis_linearIndependent k)).2.2 v
  change v ∈ Submodule.span (ZMod 2) {x | x ∈ homKernelBasis M} ↔
      v ∈ Submodule.span (ZMod 2)
        {x | x ∈ List.ofFn fun j : Fin k ↦ Pi.single j (1 : ZMod 2)} ∧
      ∀ a ∈ List.finRange m, dotZ2 (M a) v = 0 at h
  rw [h, and_iff_right htop]
  exact ⟨fun hall i ↦ hall i (List.mem_finRange i), fun hall i _ ↦ hall i⟩

/-- Executable basis of all affine solutions `(a, σ)` satisfying `∀ i, ∑ j, B i j * a j = σ`. -/
def affineKernelBasis {m k : ℕ} (B : Fin m → Fin k → ZMod 2) :
    List ((Fin k → ZMod 2) × ZMod 2) :=
  (homKernelBasis (fun i : Fin m ↦ (Fin.snoc (B i) (1 : ZMod 2) : Fin (k + 1) → ZMod 2))).map
    fun v ↦ (fun j : Fin k ↦ v j.castSucc, v (Fin.last k))

private lemma dotZ2_snoc_one {k : ℕ} (b : Fin k → ZMod 2) (v : Fin (k + 1) → ZMod 2) :
    dotZ2 (Fin.snoc b (1 : ZMod 2) : Fin (k + 1) → ZMod 2) v = 0 ↔
      ∑ j : Fin k, b j * v j.castSucc = v (Fin.last k) := by
  simp only [dotZ2, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  rcases zmod2_cases (∑ j : Fin k, b j * v j.castSucc) with h1 | h1 <;>
    rcases zmod2_cases (v (Fin.last k)) with h2 | h2 <;> (rw [h1, h2]; decide)

theorem affineKernelBasis_mem_sol {m k : ℕ} (B : Fin m → Fin k → ZMod 2)
    {p : (Fin k → ZMod 2) × ZMod 2} (hp : p ∈ affineKernelBasis B) (i : Fin m) :
    ∑ j : Fin k, B i j * p.1 j = p.2 := by
  rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
  have hker := (homKernelBasis_mem_span_iff
    (fun i : Fin m ↦ (Fin.snoc (B i) (1 : ZMod 2) : Fin (k + 1) → ZMod 2)) v).mp
    (Submodule.subset_span hv) i
  exact (dotZ2_snoc_one (B i) v).mp hker

theorem affineKernelBasis_complete {m k : ℕ} (B : Fin m → Fin k → ZMod 2)
    (a : Fin k → ZMod 2) (σ : ZMod 2)
    (hsol : ∀ i : Fin m, ∑ j : Fin k, B i j * a j = σ) :
    (a, σ) ∈ Submodule.span (ZMod 2) {p | p ∈ affineKernelBasis B} := by
  let v : Fin (k + 1) → ZMod 2 := Fin.snoc a σ
  have hv_mem : v ∈ Submodule.span (ZMod 2)
      {x | x ∈ homKernelBasis
        (fun i : Fin m ↦ (Fin.snoc (B i) (1 : ZMod 2) : Fin (k + 1) → ZMod 2))} := by
    rw [homKernelBasis_mem_span_iff]
    intro i
    rw [dotZ2_snoc_one]
    simpa [v] using hsol i
  let φ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ((Fin k → ZMod 2) × ZMod 2) :=
    { toFun := fun w ↦ (fun j : Fin k ↦ w j.castSucc, w (Fin.last k))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφv : φ v = (a, σ) := by
    apply Prod.ext
    · funext j; simp [φ, v]
    · simp [φ, v]
  rw [← hφv]
  have hmap := Submodule.mem_map_of_mem (f := φ) hv_mem
  rw [Submodule.map_span] at hmap
  have himg : φ '' {x | x ∈ homKernelBasis
        (fun i : Fin m ↦ (Fin.snoc (B i) (1 : ZMod 2) : Fin (k + 1) → ZMod 2))} =
      {p | p ∈ affineKernelBasis B} := by
    ext p
    simp [affineKernelBasis, φ]
  rwa [himg] at hmap

theorem affineKernelBasis_fst_linearIndependent {m k : ℕ} (hm : 0 < m)
    (B : Fin m → Fin k → ZMod 2) :
    LinearIndependent (ZMod 2)
      (fun idx : Fin (affineKernelBasis B).length ↦ ((affineKernelBasis B).get idx).1) := by
  let M : Fin m → Fin (k + 1) → ZMod 2 := fun i ↦ Fin.snoc (B i) (1 : ZMod 2)
  have hind := homKernelBasis_linearIndependent M
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  set K := homKernelBasis M
  have hlen : (affineKernelBasis B).length = K.length := List.length_map _
  let c' : Fin K.length → ZMod 2 := fun i ↦ c (i.cast hlen.symm)
  let w : Fin (k + 1) → ZMod 2 := ∑ i : Fin K.length, c' i • K.get i
  have hw_ker : dotZ2 (M ⟨0, hm⟩) w = 0 := by
    have hmem : w ∈ Submodule.span (ZMod 2) {x | x ∈ K} :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (List.get_mem K i))
    exact (homKernelBasis_mem_span_iff M w).mp hmem ⟨0, hm⟩
  have hw_cast : ∀ j : Fin k, w j.castSucc = 0 := by
    intro j
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i : Fin K.length, c' i * K.get i j.castSucc) =
        ∑ idx : Fin (affineKernelBasis B).length, c idx * ((affineKernelBasis B).get idx).1 j := by
      refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i ↦ ?_
      have hget : ((affineKernelBasis B).get (finCongr hlen.symm i)).1 j =
          K.get i j.castSucc := by
        simp only [affineKernelBasis, K, M, List.get_eq_getElem, List.getElem_map]
        rfl
      rw [hget]; rfl
    rw [hsum]
    exact hj
  have hw_last : w (Fin.last k) = 0 := by
    have hsol := (dotZ2_snoc_one (B ⟨0, hm⟩) w).mp hw_ker
    have h0 : (∑ j : Fin k, B ⟨0, hm⟩ j * w j.castSucc) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hw_cast j, mul_zero]
    exact (h0.symm.trans hsol).symm
  have hw0 : w = 0 := by
    funext j
    refine Fin.lastCases hw_last hw_cast j
  have hc'0 := hind c' hw0
  intro idx
  have h := hc'0 (idx.cast hlen)
  have hidx : (idx.cast hlen).cast hlen.symm = idx := Fin.ext rfl
  simpa [c', hidx] using h

theorem affineKernelBasis_length_le {m k : ℕ} (hm : 0 < m) (B : Fin m → Fin k → ZMod 2) :
    (affineKernelBasis B).length ≤ k := by
  have hind := affineKernelBasis_fst_linearIndependent hm B
  have hle := hind.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-! ### 2. Incremental symplectic echelon basis for Pauli operators -/

/-- Identify `SymplecticSpace n` with `Fin (2 * n) → ZMod 2`. -/
def sympToVec2n {n : ℕ} (v : SymplecticSpace n) : Fin (2 * n) → ZMod 2 :=
  fun i ↦ if h : i.1 < n then (v ⟨i.1, h⟩).1 else (v ⟨i.1 - n, by omega⟩).2

/-- Linear equivalence between `SymplecticSpace n` and `Fin (2 * n) → ZMod 2`. -/
def sympToVec2nEquiv (n : ℕ) : SymplecticSpace n ≃ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun := sympToVec2n
  invFun w q := (w ⟨q.1, by omega⟩, w ⟨n + q.1, by omega⟩)
  map_add' u v := by
    funext i; dsimp only [sympToVec2n, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by
    funext i; dsimp only [sympToVec2n, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  left_inv v := by
    funext q
    apply Prod.ext
    · dsimp only [sympToVec2n]
      rw [dite_eq_left (by omega)]
    · dsimp only [sympToVec2n]
      rw [dite_eq_right (by omega)]
      congr 2; apply Fin.ext; dsimp; omega
  right_inv w := by
    funext i
    dsimp only [sympToVec2n]
    split_ifs with h
    · congr 1
    · congr 1; apply Fin.ext; dsimp; omega

/-- Incremental state maintaining a linearly independent list of Pauli operators together with an
upper-triangular row-echelon basis of their symplectic vectors. -/
structure SympBasisState (n : ℕ) where
  /-- Linearly independent Pauli operators accumulated so far. -/
  gens : List (PauliOp (Fin n))
  /-- Pivot-index / reduced-row pairs spanning the same `2n`-bit symplectic subspace. -/
  echelon : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2))

namespace SympBasisState

variable {n : ℕ}

/-- Empty incremental symplectic basis state. -/
def empty (n : ℕ) : SympBasisState n := ⟨[], []⟩

@[simp] theorem gens_empty (n : ℕ) : (empty n).gens = [] := by rfl

/-- Reduce a `2n`-bit vector against an echelon list. -/
def reduceVec (echelon : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)))
    (v : Fin (2 * n) → ZMod 2) : Fin (2 * n) → ZMod 2 :=
  echelon.foldl (fun w pr ↦ if w pr.1 = 0 then w else w + pr.2) v

private lemma reduceVec_cons (pr : Fin (2 * n) × (Fin (2 * n) → ZMod 2))
    (rest : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2))) (v : Fin (2 * n) → ZMod 2) :
    reduceVec (pr :: rest) v = reduceVec rest (if v pr.1 = 0 then v else v + pr.2) := rfl

/-- Add Pauli operator `P` to `st` if its symplectic vector is not already in the span of `st`. -/
def addOne (st : SympBasisState n) (P : PauliOp (Fin n)) : SympBasisState n :=
  let w := reduceVec st.echelon (sympToVec2n P.symplecticVec)
  match (List.finRange (2 * n)).find? fun c ↦ w c ≠ 0 with
  | none => st
  | some piv => ⟨st.gens ++ [P], st.echelon ++ [(piv, w)]⟩

/-- Fold `addOne` over a list of candidate Pauli operators. -/
def addList (st : SympBasisState n) (L : List (PauliOp (Fin n))) : SympBasisState n :=
  L.foldl addOne st

/-- Symplectic subspace spanned by the operators stored in `st`. -/
def sympSpan (st : SympBasisState n) : Submodule (ZMod 2) (SymplecticSpace n) :=
  Submodule.span (ZMod 2) {v | ∃ P ∈ st.gens, P.symplecticVec = v}

theorem sympSpan_eq_span_gens (st : SympBasisState n) :
    st.sympSpan = Submodule.span (ZMod 2) {v | ∃ P ∈ st.gens, P.symplecticVec = v} := by rfl

/-- Structural validity invariant of `SympBasisState`. -/
def Valid (st : SympBasisState n) : Prop :=
  st.gens.length = st.echelon.length ∧
    LinearIndependent (ZMod 2) (fun i : Fin st.gens.length ↦ (st.gens.get i).symplecticVec) ∧
    (∀ pr ∈ st.echelon, pr.2 pr.1 = 1) ∧
    (∀ i j : Fin st.echelon.length, i.1 < j.1 →
      (st.echelon.get j).2 (st.echelon.get i).1 = 0) ∧
    Submodule.span (ZMod 2) {w | ∃ pr ∈ st.echelon, pr.2 = w} =
      Submodule.map (sympToVec2nEquiv n).toLinearMap st.sympSpan

theorem valid_empty (n : ℕ) : (empty n).Valid := by
  dsimp only [Valid, empty, List.length_nil]
  refine ⟨rfl, linearIndependent_empty_type, fun _ h ↦ by simp at h,
    fun i _ _ ↦ Fin.elim0 i, ?_⟩
  simp [sympSpan]

private lemma reduceVec_sub_mem (echelon : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)))
    (v : Fin (2 * n) → ZMod 2) :
    reduceVec echelon v - v ∈ Submodule.span (ZMod 2) {w | ∃ pr ∈ echelon, pr.2 = w} := by
  induction echelon generalizing v with
  | nil => simp [reduceVec]
  | cons pr rest ih =>
      rw [reduceVec_cons]
      let v' := if v pr.1 = 0 then v else v + pr.2
      have h1 : reduceVec rest v' - v' ∈
          Submodule.span (ZMod 2) {w | ∃ p ∈ pr :: rest, p.2 = w} := by
        refine Submodule.span_mono ?_ (ih v')
        rintro w ⟨p, hp, rfl⟩
        exact ⟨p, List.mem_cons_of_mem pr hp, rfl⟩
      have h2 : v' - v ∈ Submodule.span (ZMod 2) {w | ∃ p ∈ pr :: rest, p.2 = w} := by
        dsimp only [v']
        split_ifs
        · simp
        · rw [add_sub_cancel_left]
          exact Submodule.subset_span ⟨pr, List.mem_cons_self, rfl⟩
      have hcomb : reduceVec rest v' - v = (reduceVec rest v' - v') + (v' - v) := by abel
      change reduceVec rest v' - v ∈ _
      rw [hcomb]
      exact Submodule.add_mem _ h1 h2

private lemma reduceVec_zero_at_pivots (echelon : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)))
    (hpiv1 : ∀ pr ∈ echelon, pr.2 pr.1 = 1)
    (htri : ∀ i j : Fin echelon.length, i.1 < j.1 →
      (echelon.get j).2 (echelon.get i).1 = 0)
    (v : Fin (2 * n) → ZMod 2) :
    ∀ pr ∈ echelon, reduceVec echelon v pr.1 = 0 := by
  induction echelon generalizing v with
  | nil => intro _ h; simp at h
  | cons pr rest ih =>
      have hpiv1' : ∀ p ∈ rest, p.2 p.1 = 1 := fun p hp ↦ hpiv1 p (List.mem_cons_of_mem pr hp)
      have htri' : ∀ i j : Fin rest.length, i.1 < j.1 →
          (rest.get j).2 (rest.get i).1 = 0 := fun i j hij ↦ by
        simpa using htri i.succ j.succ (Nat.succ_lt_succ hij)
      have hrest_pr : ∀ p ∈ rest, p.2 pr.1 = 0 := by
        intro p hp
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
        simpa using htri ⟨0, by simp⟩ j.succ (by simp)
      let v' := if v pr.1 = 0 then v else v + pr.2
      have hv'_pr : v' pr.1 = 0 := by
        dsimp only [v']
        split_ifs with h0
        · exact h0
        · have h1 : v pr.1 = 1 := (zmod2_cases _).resolve_left h0
          rw [Pi.add_apply, h1, hpiv1 pr List.mem_cons_self, zmod2_add_self]
      have hfold_pres : ∀ (L : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2))),
          (∀ p ∈ L, p.2 pr.1 = 0) → ∀ u : Fin (2 * n) → ZMod 2,
            reduceVec L u pr.1 = u pr.1 := by
        intro L hL
        induction L with
        | nil => intro u; rfl
        | cons p ps ihL =>
            intro u
            rw [reduceVec_cons, ihL (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))]
            split_ifs
            · rfl
            · rw [Pi.add_apply, hL p List.mem_cons_self, add_zero]
      intro q hq
      rw [reduceVec_cons]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hfold_pres rest hrest_pr v').trans hv'_pr
      · exact ih hpiv1' htri' v' q hq

private lemma addOne_eq_of_find_none (st : SympBasisState n) (P : PauliOp (Fin n))
    (hfind : (List.finRange (2 * n)).find?
      (fun c ↦ reduceVec st.echelon (sympToVec2n P.symplecticVec) c ≠ 0) = none) :
    st.addOne P = st := by
  dsimp only [addOne]; rw [hfind]

private lemma addOne_eq_of_find_some (st : SympBasisState n) (P : PauliOp (Fin n))
    {piv : Fin (2 * n)}
    (hfind : (List.finRange (2 * n)).find?
      (fun c ↦ reduceVec st.echelon (sympToVec2n P.symplecticVec) c ≠ 0) = some piv) :
    st.addOne P = ⟨st.gens ++ [P],
      st.echelon ++ [(piv, reduceVec st.echelon (sympToVec2n P.symplecticVec))]⟩ := by
  dsimp only [addOne]; rw [hfind]

theorem valid_addOne {st : SympBasisState n} (hvalid : st.Valid) (P : PauliOp (Fin n)) :
    (st.addOne P).Valid := by
  obtain ⟨hlen, hind, hpiv1, htri, hspan⟩ := hvalid
  set w := reduceVec st.echelon (sympToVec2n P.symplecticVec)
  cases hfind : (List.finRange (2 * n)).find? fun c ↦ w c ≠ 0 with
  | none =>
      rw [addOne_eq_of_find_none st P hfind]
      exact ⟨hlen, hind, hpiv1, htri, hspan⟩
  | some piv =>
      rw [addOne_eq_of_find_some st P hfind]
      have hpiv_ne : w piv ≠ 0 := by simpa using List.find?_some hfind
      have hpiv_one : w piv = 1 := (zmod2_cases _).resolve_left hpiv_ne
      have hw_not_mem : w ∉ Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon, pr.2 = u} := by
        intro hmem
        have hzero : ∀ pr ∈ st.echelon, w pr.1 = 0 := reduceVec_zero_at_pivots _ hpiv1 htri _
        have hrepr : ∀ u ∈ Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon, pr.2 = u},
            (∀ pr ∈ st.echelon, u pr.1 = 0) → u = 0 := by
          intro u hu
          rw [Submodule.mem_span_set] at hu
          rcases hu with ⟨c, hcsupp, rfl⟩
          intro hu0
          have haux : ∀ (L : List (Fin (2 * n) × (Fin (2 * n) → ZMod 2)))
              (hp1 : ∀ pr ∈ L, pr.2 pr.1 = 1)
              (htr : ∀ i j : Fin L.length, i.1 < j.1 → (L.get j).2 (L.get i).1 = 0)
              (coeff : Fin L.length → ZMod 2),
              (∀ pr ∈ L, (∑ i : Fin L.length, coeff i • (L.get i).2) pr.1 = 0) →
              ∀ i : Fin L.length, coeff i = 0 := by
            intro L
            induction L with
            | nil => intro _ _ _ _ i; exact Fin.elim0 i
            | cons pr rest ihL =>
                intro hp1 htr coeff h0
                have hget0 : (pr :: rest).get 0 = pr := rfl
                have hgetS : ∀ i : Fin rest.length, (pr :: rest).get i.succ = rest.get i :=
                  fun _ ↦ rfl
                have hc0 : coeff 0 = 0 := by
                  have hpr := h0 pr List.mem_cons_self
                  dsimp only [List.length_cons] at hpr
                  rw [Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] at hpr
                  simp only [hget0, hgetS] at hpr
                  have htail : (∑ i : Fin rest.length,
                      (coeff i.succ • (rest.get i).2) pr.1) = 0 := by
                    refine Finset.sum_eq_zero fun i _ ↦ ?_
                    have htr0 := htr 0 i.succ (by simp)
                    rw [hget0, hgetS] at htr0
                    rw [Pi.smul_apply, htr0, smul_zero]
                  rw [htail, add_zero, smul_eq_mul, hp1 pr List.mem_cons_self, mul_one] at hpr
                  exact hpr
                have hrest_zero : ∀ i : Fin rest.length, coeff i.succ = 0 := by
                  refine ihL (fun p hp ↦ hp1 p (List.mem_cons_of_mem pr hp))
                    (fun i j hij ↦ by simpa using htr i.succ j.succ (Nat.succ_lt_succ hij))
                    (fun i ↦ coeff i.succ) fun p hp ↦ ?_
                  have hp0 := h0 p (List.mem_cons_of_mem pr hp)
                  dsimp only [List.length_cons] at hp0
                  rw [Fin.sum_univ_succ, Pi.add_apply, hc0, zero_smul, Pi.zero_apply,
                    zero_add] at hp0
                  simpa [hgetS] using hp0
                exact Fin.cases hc0 hrest_zero
          have hmem_range : c.sum (fun u a ↦ a • u) ∈
              Submodule.span (ZMod 2) (Set.range fun i : Fin st.echelon.length ↦
                (st.echelon.get i).2) := by
            refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ ?_
            rcases hcsupp hu with ⟨pr, hpr, rfl⟩
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpr
            exact Submodule.subset_span ⟨i, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem_range
          rcases hmem_range with ⟨coeff, hcoeff⟩
          rw [← hcoeff] at hu0 ⊢
          have hall0 := haux st.echelon hpiv1 htri coeff hu0
          simp [hall0]
        exact hpiv_ne (congrFun (hrepr w hmem hzero) piv)
      have hP_not_mem : P.symplecticVec ∉ st.sympSpan := by
        intro hPmem
        have hmap : sympToVec2n P.symplecticVec ∈
            Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon, pr.2 = u} := by
          rw [hspan]
          exact ⟨P.symplecticVec, hPmem, rfl⟩
        have hsub := reduceVec_sub_mem st.echelon (sympToVec2n P.symplecticVec)
        have hadd := Submodule.add_mem _ hsub hmap
        rw [sub_add_cancel] at hadd
        exact hw_not_mem hadd
      have hind_new : LinearIndependent (ZMod 2)
          (fun i : Fin (st.gens ++ [P]).length ↦ ((st.gens ++ [P]).get i).symplecticVec) := by
        rw [Fintype.linearIndependent_iff] at hind ⊢
        intro c hc
        let n0 := st.gens.length
        have hlen_eq : (st.gens ++ [P]).length = n0 + 1 := by simp [n0]
        let c' : Fin (n0 + 1) → ZMod 2 := fun i ↦ c (i.cast hlen_eq.symm)
        have hsum : (∑ i : Fin n0, c' i.castSucc • (st.gens.get i).symplecticVec) +
            c' (Fin.last n0) • P.symplecticVec = 0 := by
          have h1 : (∑ i : Fin (st.gens ++ [P]).length,
              c i • ((st.gens ++ [P]).get i).symplecticVec) =
              ∑ i : Fin (n0 + 1),
                c' i • ((st.gens ++ [P]).get (i.cast hlen_eq.symm)).symplecticVec :=
            Fintype.sum_equiv (finCongr hlen_eq) _ _ fun i ↦ by
              congr 2
          rw [h1, Fin.sum_univ_castSucc] at hc
          convert hc using 2
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 2
            simp [List.get_eq_getElem, List.getElem_append_left i.2]
          · congr 2
            simp [List.get_eq_getElem, n0]
        have hlast0 : c' (Fin.last n0) = 0 := by
          by_contra hne
          have h1 : c' (Fin.last n0) = 1 := (zmod2_cases _).resolve_left hne
          rw [h1, one_smul] at hsum
          have hPeq : P.symplecticVec =
              -(∑ i : Fin n0, c' i.castSucc • (st.gens.get i).symplecticVec) :=
            eq_neg_of_add_eq_zero_right hsum
          apply hP_not_mem
          rw [hPeq]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨st.gens.get i, List.get_mem _ i, rfl⟩))
        rw [hlast0, zero_smul, add_zero] at hsum
        have hinit0 := hind (fun i ↦ c' i.castSucc) hsum
        intro idx
        have hidx : idx = (idx.cast hlen_eq).cast hlen_eq.symm := Fin.ext rfl
        rw [hidx]
        change c' (idx.cast hlen_eq) = 0
        exact Fin.lastCases hlast0 hinit0 (idx.cast hlen_eq)
      refine ⟨by simp [hlen], hind_new, ?_, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_append.mp hpr with hpr | hpr
        · exact hpiv1 pr hpr
        · simp only [List.mem_singleton] at hpr; subst hpr; exact hpiv_one
      · intro i j hij
        by_cases hj : j.1 < st.echelon.length
        · have hi : i.1 < st.echelon.length := lt_trans hij hj
          have hgi : (st.echelon ++ [(piv, w)]).get i = st.echelon.get ⟨i.1, hi⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hi]
          have hgj : (st.echelon ++ [(piv, w)]).get j = st.echelon.get ⟨j.1, hj⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hj]
          rw [hgi, hgj]
          exact htri ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        · have hj_eq : j.1 = st.echelon.length := by
            have := j.2; simp at this; omega
          have hi : i.1 < st.echelon.length := by omega
          have hgi : (st.echelon ++ [(piv, w)]).get i = st.echelon.get ⟨i.1, hi⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hi]
          have hgj : (st.echelon ++ [(piv, w)]).get j = (piv, w) := by
            simp [List.get_eq_getElem, hj_eq]
          rw [hgi, hgj]
          exact reduceVec_zero_at_pivots _ hpiv1 htri _ _ (List.get_mem _ ⟨i.1, hi⟩)
      · apply le_antisymm
        · rw [Submodule.span_le]
          rintro u ⟨pr, hpr, rfl⟩
          rcases List.mem_append.mp hpr with hpr | hpr
          · have hu : pr.2 ∈ Submodule.map (sympToVec2nEquiv n).toLinearMap st.sympSpan := by
              rw [← hspan]; exact Submodule.subset_span ⟨pr, hpr, rfl⟩
            refine Submodule.map_mono ?_ hu
            refine Submodule.span_mono ?_
            rintro v ⟨Q, hQ, rfl⟩; exact ⟨Q, List.mem_append_left _ hQ, rfl⟩
          · simp only [List.mem_singleton] at hpr; subst hpr
            have hsub := reduceVec_sub_mem st.echelon (sympToVec2n P.symplecticVec)
            rw [hspan] at hsub
            have hsub' : w - sympToVec2n P.symplecticVec ∈
                Submodule.map (sympToVec2nEquiv n).toLinearMap
                  (SympBasisState.sympSpan ⟨st.gens ++ [P], st.echelon ++ [(piv, w)]⟩) := by
              refine Submodule.map_mono ?_ hsub
              refine Submodule.span_mono ?_
              rintro v ⟨Q, hQ, rfl⟩; exact ⟨Q, List.mem_append_left _ hQ, rfl⟩
            have hP' : sympToVec2n P.symplecticVec ∈
                Submodule.map (sympToVec2nEquiv n).toLinearMap
                  (SympBasisState.sympSpan ⟨st.gens ++ [P], st.echelon ++ [(piv, w)]⟩) :=
              ⟨P.symplecticVec, Submodule.subset_span ⟨P, List.mem_append_right _ (by simp), rfl⟩,
                rfl⟩
            have hadd := Submodule.add_mem _ hsub' hP'
            rwa [sub_add_cancel] at hadd
        · rw [Submodule.map_le_iff_le_comap, sympSpan, Submodule.span_le]
          rintro v ⟨Q, hQ, rfl⟩
          change sympToVec2n Q.symplecticVec ∈
            Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon ++ [(piv, w)], pr.2 = u}
          rcases List.mem_append.mp hQ with hQ | hQ
          · have h1 : sympToVec2n Q.symplecticVec ∈
                Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon, pr.2 = u} := by
              rw [hspan]; exact ⟨Q.symplecticVec, Submodule.subset_span ⟨Q, hQ, rfl⟩, rfl⟩
            refine Submodule.span_mono ?_ h1
            rintro u ⟨pr, hpr, rfl⟩; exact ⟨pr, List.mem_append_left _ hpr, rfl⟩
          · simp only [List.mem_singleton] at hQ; subst hQ
            have hsub : w - sympToVec2n Q.symplecticVec ∈
                Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon ++ [(piv, w)], pr.2 = u} := by
              refine Submodule.span_mono ?_
                (reduceVec_sub_mem st.echelon (sympToVec2n Q.symplecticVec))
              rintro u ⟨pr, hpr, rfl⟩; exact ⟨pr, List.mem_append_left _ hpr, rfl⟩
            have hw' : w ∈
                Submodule.span (ZMod 2) {u | ∃ pr ∈ st.echelon ++ [(piv, w)], pr.2 = u} :=
              Submodule.subset_span ⟨(piv, w), List.mem_append_right _ (by simp), rfl⟩
            have hdiff := Submodule.sub_mem _ hw' hsub
            simpa [sub_sub_cancel] using hdiff

theorem valid_addList {st : SympBasisState n} (hvalid : st.Valid) (L : List (PauliOp (Fin n))) :
    (st.addList L).Valid := by
  induction L generalizing st with
  | nil => exact hvalid
  | cons P Ps ih => exact ih (valid_addOne hvalid P)

theorem valid_gens_linearIndependent {st : SympBasisState n} (hvalid : st.Valid) :
    LinearIndependent (ZMod 2) (fun i : Fin st.gens.length ↦ (st.gens.get i).symplecticVec) :=
  hvalid.2.1

theorem valid_gens_length_le {st : SympBasisState n} (hvalid : st.Valid) :
    st.gens.length ≤ 2 * n := by
  have hle := hvalid.2.1.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_symplecticSpace] at hle
  exact hle

theorem mem_gens_addOne_or (st : SympBasisState n) (P Q : PauliOp (Fin n))
    (hQ : Q ∈ (st.addOne P).gens) : Q ∈ st.gens ∨ Q = P := by
  cases hfind : (List.finRange (2 * n)).find?
      fun c ↦ reduceVec st.echelon (sympToVec2n P.symplecticVec) c ≠ 0 with
  | none =>
      rw [addOne_eq_of_find_none st P hfind] at hQ
      exact Or.inl hQ
  | some piv =>
      rw [addOne_eq_of_find_some st P hfind] at hQ
      rcases List.mem_append.mp hQ with hQ | hQ
      · exact Or.inl hQ
      · simp only [List.mem_singleton] at hQ; exact Or.inr hQ

theorem mem_gens_addList_or (st : SympBasisState n) (L : List (PauliOp (Fin n)))
    (Q : PauliOp (Fin n)) (hQ : Q ∈ (st.addList L).gens) :
    Q ∈ st.gens ∨ Q ∈ L := by
  induction L generalizing st with
  | nil => exact Or.inl hQ
  | cons P Ps ih =>
      rcases ih (st.addOne P) hQ with h1 | h2
      · rcases mem_gens_addOne_or st P Q h1 with hst | rfl
        · exact Or.inl hst
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem P h2)

theorem sympSpan_le_addOne (st : SympBasisState n) (P : PauliOp (Fin n)) :
    st.sympSpan ≤ (st.addOne P).sympSpan := by
  cases hfind : (List.finRange (2 * n)).find?
      fun c ↦ reduceVec st.echelon (sympToVec2n P.symplecticVec) c ≠ 0 with
  | none =>
      rw [addOne_eq_of_find_none st P hfind]
  | some piv =>
      rw [addOne_eq_of_find_some st P hfind]
      refine Submodule.span_mono ?_
      rintro v ⟨Q, hQ, rfl⟩
      exact ⟨Q, List.mem_append_left _ hQ, rfl⟩

theorem mem_sympSpan_addOne {st : SympBasisState n} (hvalid : st.Valid) (P : PauliOp (Fin n)) :
    P.symplecticVec ∈ (st.addOne P).sympSpan := by
  set w := reduceVec st.echelon (sympToVec2n P.symplecticVec)
  cases hfind : (List.finRange (2 * n)).find? fun c ↦ w c ≠ 0 with
  | none =>
      rw [addOne_eq_of_find_none st P hfind]
      have hw0 : w = 0 := by
        funext c
        by_contra hc
        simp only [Pi.zero_apply] at hc
        have hnone := List.find?_eq_none.mp hfind c (List.mem_finRange c)
        exact hc (by simpa using hnone)
      have hsub := reduceVec_sub_mem st.echelon (sympToVec2n P.symplecticVec)
      change w - sympToVec2n P.symplecticVec ∈ _ at hsub
      rw [hw0, zero_sub, hvalid.2.2.2.2] at hsub
      rcases Submodule.neg_mem _ hsub with ⟨v, hv, hveq⟩
      rw [neg_neg] at hveq
      have hv_eq : v = P.symplecticVec := (sympToVec2nEquiv n).injective hveq
      exact hv_eq ▸ hv
  | some piv =>
      rw [addOne_eq_of_find_some st P hfind]
      exact Submodule.subset_span ⟨P, List.mem_append_right _ (by simp), rfl⟩

theorem sympSpan_le_addList (st : SympBasisState n) (L : List (PauliOp (Fin n))) :
    st.sympSpan ≤ (st.addList L).sympSpan := by
  induction L generalizing st with
  | nil => exact le_rfl
  | cons P Ps ih => exact (sympSpan_le_addOne st P).trans (ih (st.addOne P))

theorem mem_sympSpan_addList {st : SympBasisState n} (hvalid : st.Valid)
    (L : List (PauliOp (Fin n))) {P : PauliOp (Fin n)} (hP : P ∈ L) :
    P.symplecticVec ∈ (st.addList L).sympSpan := by
  induction L generalizing st with
  | nil => simp at hP
  | cons Q Qs ih =>
      rcases List.mem_cons.mp hP with rfl | hP
      · exact sympSpan_le_addList (st.addOne P) Qs (mem_sympSpan_addOne hvalid P)
      · exact ih (valid_addOne hvalid Q) hP

end SympBasisState

end

end Papers.arxiv_2308_07014
