module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.UniformConvergence
import Mathlib.Topology.Instances.Discrete

/-!
# Section 4 of `arXiv:2308.09557v1`: Spaces Not Distinguishing $\sigma$-Uniform Convergence

This module formalizes Section 4 of Rafał Filipów and Adam Kwela, *Spaces not distinguishing ideal
pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`, `paper.tex:793-1199`) under
standard Lean axioms:

1. **Theorem 4.3** (`thm:pointwise-implies-quasinormal:necessary-condition`,
   `thm:quasinormal-implies-sigma-uniform:necessary-condition`,
   `thm:pointwise-implies-sigma-uniform:necessary-condition`, `paper.tex:793-965`):
   cardinality-bounded implication chains for $\mathcal{I}$-p $\Rightarrow$ $\mathcal{J}$-qn,
   $\mathcal{J}$-qn $\Rightarrow$ $\mathcal{K}$-$\sigma$-u, and $\mathcal{I}$-p $\Rightarrow$
   $\mathcal{K}$-$\sigma$-u on nonempty topological spaces.
2. **Corollary 4.4** (`paper.tex:966-974`): for distinct free ideals $\mathcal{I} \neq
   \mathcal{J}$ on $\mathbb{N}$,
   $\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{J}\text{-}\sigma\text{-u}) =
   \mathrm{non}(\mathcal{I}\text{-p}, \mathcal{J}\text{-qn}) =
   \mathrm{non}(\mathcal{I}\text{-qn}, \mathcal{J}\text{-}\sigma\text{-u}) = 1$.
3. **Proposition 4.5** (`prop:quasinormal-convergence:restriction-to-less-than-bs-sets`,
   `prop:sigma-uniform-convergence:restriction-to-less-than-bsigma-sets`, `paper.tex:977-1039`):
   stability of $\mathcal{I}$-qn and $\mathcal{I}$-$\sigma$-u convergence under covers of size
   strictly below $\mathfrak{b}_s(\mathcal{I})$ and $\mathfrak{b}_\sigma(\mathcal{I})$.
4. **Theorem 4.6** (`thm:pointwise-implies-quasinormal:sufficient-condition-for-discrete-space`,
   `thm:pointwise-implies-sigma-uniform:sufficient-condition-for-discrete-space`,
   `thm:quasinormal-implies-sigma-uniform:sufficient-condition-for-discrete-space`,
   `paper.tex:1044-1160`): exact cardinal characterizations on discrete topological spaces.
5. **Corollary 4.7** (`cor:quasinormal-versus-sigma-uniform:non`,
   `cor:pointwise-versus-quasinormal:non`, `cor:pointwise-versus-sigma-uniform:non`,
   `paper.tex:1169-1199`): exact values of $\mathrm{non}(\mathcal{I}\text{-p},
   \mathcal{I}\text{-}\sigma\text{-u})$, $\mathrm{non}(\mathcal{I}\text{-p},
   \mathcal{I}\text{-qn})$, and $\mathrm{non}(\mathcal{I}\text{-qn},
   \mathcal{I}\text{-}\sigma\text{-u})$.

## Main declarations

- `Papers.arxiv_2308_09557.thm_pointwise_implies_quasiNormal_of_card_lt`,
  `Papers.arxiv_2308_09557.thm_quasiNormal_implies_sigmaUniform_of_card_lt`,
  `Papers.arxiv_2308_09557.thm_pointwise_implies_sigmaUniform_of_card_lt`
- `Papers.arxiv_2308_09557.le_of_pointwise_implies_quasiNormal`,
  `Papers.arxiv_2308_09557.le_of_quasiNormal_implies_sigmaUniform`,
  `Papers.arxiv_2308_09557.le_of_pointwise_implies_sigmaUniform`
- `Papers.arxiv_2308_09557.thm_pointwise_implies_quasiNormal_necessary`,
  `Papers.arxiv_2308_09557.thm_quasiNormal_implies_sigmaUniform_necessary`,
  `Papers.arxiv_2308_09557.thm_pointwise_implies_sigmaUniform_necessary`
- `Papers.arxiv_2308_09557.cor_nonConv_ne_ideal_eq_one`
- `Papers.arxiv_2308_09557.prop_quasiNormal_iUnion_of_card_lt_bSubSOne`,
  `Papers.arxiv_2308_09557.prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne`
- `Papers.arxiv_2308_09557.thm_discrete_pointwise_implies_quasiNormal_iff`,
  `Papers.arxiv_2308_09557.thm_discrete_pointwise_implies_sigmaUniform_iff`,
  `Papers.arxiv_2308_09557.thm_discrete_quasiNormal_implies_sigmaUniform_iff`
- `Papers.arxiv_2308_09557.cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne`,
  `Papers.arxiv_2308_09557.cor_nonConv_pointwise_quasiNormal_eq_bSubSOne`,
  `Papers.arxiv_2308_09557.cor_nonConv_quasiNormal_sigmaUniform_eq_addOmegaOne`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 4
(`paper.tex:793-1199`).
-/

public section

universe u v

namespace Papers.arxiv_2308_09557

open Filter Function Order Set
open scoped Cardinal Topology

/-! ### Private Helpers -/

private theorem biUnion_mem_ideal {α ι : Type*} {I : Order.Ideal (Set ι)}
    (s : Finset α) {g : α → Set ι} (hg : ∀ a ∈ s, g a ∈ I) :
    (⋃ a ∈ s, g a) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using I.bot_mem
  | @insert a s has ih =>
    have heq : (⋃ b ∈ insert a s, g b) = g a ∪ ⋃ b ∈ s, g b := by
      ext i; simp [Finset.mem_insert]
    rw [heq]
    exact I.sup_mem (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private theorem exists_forall_ge_of_finite_compl {P : ℕ → Prop}
    (hfin : {k : ℕ | ¬ P k}.Finite) : ∃ m : ℕ, ∀ k ≥ m, P k := by
  refine ⟨hfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
  by_contra hnot
  have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnot)
  change k ≤ hfin.toFinset.sup id at hle
  omega

private theorem idealTendstoZero_recip {I : Order.Ideal (Set ℕ)} [hI : I.IsFree] :
    IdealTendstoZero I (fun n ↦ 1 / ((n : ℝ) + 1)) := by
  rw [idealTendstoZero_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine I.lower ?_ (hI.finite_mem (Set.finite_lt_nat N))
  intro n hn
  change |1 / ((n : ℝ) + 1)| ≥ δ at hn
  rw [abs_of_pos (by positivity)] at hn
  change n < N
  by_contra! hNn
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)
  linarith

private noncomputable def indSeq {X : Type*} (A : X → Set ℕ) : ℕ → X → ℝ :=
  fun n x ↦ by classical exact if n ∈ A x then 1 else 0

private theorem continuous_indSeq_const {X : Type*} [TopologicalSpace X]
    (A : Set ℕ) (n : ℕ) : Continuous (indSeq (fun _ : X ↦ A) n) := by
  change Continuous (fun _ : X ↦ _)
  exact continuous_const

private theorem indSeq_eq_one {X : Type*} {A : X → Set ℕ} {n : ℕ} {x : X} (h : n ∈ A x) :
    indSeq A n x = 1 := by
  classical
  dsimp only [indSeq]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private theorem indSeq_eq_zero {X : Type*} {A : X → Set ℕ} {n : ℕ} {x : X} (h : n ∉ A x) :
    indSeq A n x = 0 := by
  classical
  dsimp only [indSeq]
  exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private theorem tendstoIdealPointwise_indSeq {X : Type*} {I : Order.Ideal (Set ℕ)}
    {A : X → Set ℕ} (hA : ∀ x, A x ∈ I) : TendstoIdealPointwise I (indSeq A) := by
  rw [tendstoIdealPointwise_iff]
  intro x ε hε
  refine I.lower ?_ (hA x)
  intro n hn
  change |indSeq A n x| ≥ ε at hn
  by_contra hnA
  rw [indSeq_eq_zero hnA, abs_zero] at hn
  linarith

private theorem tendstoIdealQuasiNormal_indSeq {X : Type*} {I : Order.Ideal (Set ℕ)}
    [I.IsFree] {A : X → Set ℕ} (hA : ∀ x, A x ∈ I) :
    TendstoIdealQuasiNormal I (indSeq A) := by
  rw [tendstoIdealQuasiNormal_iff]
  refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ by positivity, idealTendstoZero_recip, fun x ↦ ?_⟩
  refine I.lower ?_ (hA x)
  intro n hn
  change |indSeq A n x| ≥ 1 / ((n : ℝ) + 1) at hn
  by_contra hnA
  rw [indSeq_eq_zero hnA, abs_zero] at hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private theorem mem_ideal_of_sigmaUniform_constIndSeq {X : Type*} [Nonempty X]
    {K : Order.Ideal (Set ℕ)} {A : Set ℕ}
    (hsu : TendstoIdealSigmaUniform K (indSeq (fun _ : X ↦ A))) : A ∈ K := by
  obtain ⟨Xk, hcov, hunif⟩ := tendstoIdealSigmaUniform_iff.mp hsu
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨k₀, hxk₀⟩ := mem_iUnion.mp (hcov ▸ mem_univ x₀)
  refine K.lower ?_ (hunif k₀ (1 / 2) (by norm_num))
  intro n hnA
  refine ⟨x₀, hxk₀, ?_⟩
  rw [indSeq_eq_one hnA, abs_one]
  norm_num

private noncomputable def recipFind {X : Type*} (E : X → ℕ → Set ℕ) : ℕ → X → ℝ :=
  fun n x ↦ by
    classical
    exact if h : ∃ k : ℕ, n ∈ E x k then 1 / ((Nat.find h : ℝ) + 1) else 0

private theorem recipFind_ge_of_mem {X : Type*} {E : X → ℕ → Set ℕ} {n k : ℕ} {x : X}
    (hn : n ∈ E x k) : 1 / ((k : ℝ) + 1) ≤ |recipFind E n x| := by
  classical
  have h : ∃ j : ℕ, n ∈ E x j := ⟨k, hn⟩
  have hval : recipFind E n x = 1 / ((Nat.find h : ℝ) + 1) := by
    dsimp only [recipFind]; exact dite_eq_left h
  rw [hval, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (Nat.find_min' h hn) 1)

private theorem tendstoIdealPointwise_recipFind {X : Type*} {I : Order.Ideal (Set ℕ)}
    {E : X → ℕ → Set ℕ} (hE : ∀ x k, E x k ∈ I) :
    TendstoIdealPointwise I (recipFind E) := by
  classical
  rw [tendstoIdealPointwise_iff]
  intro x δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine I.lower ?_ (biUnion_mem_ideal (Finset.range N) fun k _ ↦ hE x k)
  intro n hn
  change |recipFind E n x| ≥ δ at hn
  by_cases h : ∃ k : ℕ, n ∈ E x k
  · have hval : recipFind E n x = 1 / ((Nat.find h : ℝ) + 1) := by
      dsimp only [recipFind]; exact dite_eq_left h
    rw [hval, abs_of_pos (by positivity)] at hn
    have hlt : Nat.find h < N := by
      by_contra! hle
      have h1 : 1 / ((Nat.find h : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      linarith
    exact mem_biUnion (Finset.mem_range.mpr hlt) (Nat.find_spec h)
  · have hval : recipFind E n x = 0 := by
      dsimp only [recipFind]; exact dite_eq_right h
    rw [hval, abs_zero] at hn
    linarith

private theorem map_lift_lt_iff {a b : WithTop Cardinal.{0}} :
    a.map Cardinal.lift.{u, 0} < b.map Cardinal.lift.{u, 0} ↔ a < b := by
  cases a <;> cases b <;> simp [Cardinal.lift_lt]

private theorem card_range_lt_of_card_lt_map_lift {X : Type u} {β : Type}
    {c : WithTop Cardinal.{0}} (g : X → β)
    (hcard : (#X : WithTop Cardinal.{u}) < c.map Cardinal.lift.{u, 0}) :
    (#(Set.range g) : WithTop Cardinal.{0}) < c := by
  rw [← map_lift_lt_iff.{u}, WithTop.map_coe]
  refine lt_of_le_of_lt ?_ hcard
  rw [WithTop.coe_le_coe]
  simpa [Cardinal.lift_id'] using (Cardinal.mk_range_le_lift (f := g))

private theorem exists_of_card_lt_sInf {X : Type u} {α : Type}
    {S : Set α} {W : Set α → Prop} (E : X → α) (hE : ∀ x, E x ∈ S)
    (hcard : (#X : WithTop Cardinal.{u}) <
      (sInf {(#ℰ : WithTop Cardinal.{0}) |
        (ℰ : Set α) (_ : ℰ ⊆ S ∧ W ℰ)}).map Cardinal.lift.{u, 0}) :
    ¬ W (Set.range E) := by
  intro hW
  have hrange := card_range_lt_of_card_lt_map_lift E hcard
  have hsub : Set.range E ⊆ S := by rintro _ ⟨x, rfl⟩; exact hE x
  have hle : sInf {(#ℰ : WithTop Cardinal.{0}) | (ℰ : Set α) (_ : ℰ ⊆ S ∧ W ℰ)} ≤
      (#(Set.range E) : WithTop Cardinal.{0}) :=
    sInf_le ⟨Set.range E, ⟨hsub, hW⟩, rfl⟩
  exact not_lt_of_ge hle hrange

private theorem exists_witness_of_not_card_lt_sInf {X : Type u} {α : Type}
    {P : Set α → Prop} (hcard : ¬ (#X : WithTop Cardinal.{u}) <
      (sInf {(#B : WithTop Cardinal.{0}) | (B : Set α) (_ : P B)}).map Cardinal.lift.{u, 0}) :
    ∃ B : Set α, P B ∧ Cardinal.lift.{u, 0} #B ≤ #X := by
  let S : Set (WithTop Cardinal.{0}) := {(#B : WithTop Cardinal.{0}) | (B : Set α) (_ : P B)}
  have hle : (sInf S).map Cardinal.lift.{u, 0} ≤ (#X : WithTop Cardinal.{u}) := le_of_not_gt hcard
  have hne_top : sInf S ≠ ⊤ := fun htop ↦
    not_le_of_gt (WithTop.coe_lt_top (#X)) (by rwa [htop, WithTop.map_top] at hle)
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne_top (by simp [hemp])
  obtain ⟨B, hPB, hBeq⟩ := csInf_mem hne
  refine ⟨B, hPB, ?_⟩
  rwa [← hBeq, WithTop.map_coe, WithTop.coe_le_coe] at hle

private theorem exists_surj_of_lift_le {X : Type u} {B : Type} [Nonempty B]
    (h : Cardinal.lift.{u, 0} #B ≤ #X) : ∃ g : X → B, Function.Surjective g := by
  rw [← Cardinal.lift_id'.{0, u} #X] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le.{0, 0, u}.mp h
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-! ### 1. Theorem 4.3 (`paper.tex:793-965`) -/

section Theorem43

/-- **Theorem 4.3(1)(a → b)** (`thm:pointwise-implies-quasinormal:necessary-condition`):
if $|X| < \mathfrak{b}_s(\mathcal{J}, \mathcal{J}, \mathcal{I})$, then $\mathcal{I}$-pointwise
convergence implies $\mathcal{J}$-quasi-normal convergence on `X`. -/
theorem thm_pointwise_implies_quasiNormal_of_card_lt {X : Type u}
    {I J : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{u}) < (bSubS J J I).map Cardinal.lift.{u, 0})
    (hf : TendstoIdealPointwise I f) : TendstoIdealQuasiNormal J f := by
  classical
  let M : X → ℕ → Set ℕ := fun x k ↦ {n : ℕ | |f n x| ≥ 1 / ((k : ℝ) + 2)}
  have hM_mem : ∀ x k, M x k ∈ I :=
    fun x k ↦ tendstoIdealPointwise_iff.mp hf x (1 / ((k : ℝ) + 2)) (by positivity)
  have hM_mono : ∀ x, Monotone (M x) := fun x a b hab n hn ↦
    le_trans (show (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) from
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)) hn
  let E : X → ℕ → Set ℕ := fun x k ↦ match k with
    | 0 => M x 0
    | k + 1 => M x (k + 1) \ M x k
  have hE_hat : ∀ x, E x ∈ hatPI I := by
    intro x
    rw [mem_hatPI_iff]
    have hsub : ∀ k, E x k ⊆ M x k := fun k ↦ by
      cases k with | zero => exact Subset.rfl | succ _ => exact Set.sdiff_subset
    refine ⟨fun k ↦ I.lower (hsub k) (hM_mem x k), fun i j hij ↦ ?_⟩
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact hnj.2 (hM_mono x (by omega : i ≤ j') (hsub i hni))
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hni.2 (hM_mono x (by omega : j ≤ i') (hsub j hnj))
  have hE_union : ∀ x r, (⋃ k ≤ r, E x k) = M x r := by
    intro x r
    induction r with
    | zero => ext n; simp [E]
    | succ r ih =>
      ext n
      simp only [mem_iUnion, exists_prop]
      refine ⟨?_, fun hn ↦ ?_⟩
      · rintro ⟨k, hk, hnk⟩
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact hM_mono x (Nat.le_succ r) (ih ▸ mem_iUnion₂.mpr ⟨k, Nat.lt_succ_iff.mp hlt, hnk⟩)
        · exact hnk.1
      · by_cases hnr : n ∈ M x r
        · obtain ⟨k, hk, hnk⟩ := mem_iUnion₂.mp (ih.symm ▸ hnr)
          exact ⟨k, hk.trans (Nat.le_succ r), hnk⟩
        · exact ⟨r + 1, le_rfl, hn, hnr⟩
  rw [bSubS_def] at hcard
  have hnot := exists_of_card_lt_sInf E hE_hat hcard
  push Not at hnot
  obtain ⟨A, hAJ, hAx⟩ := hnot
  have hA_part := mem_partI_iff.mp hAJ
  have hA_hat := mem_hatPI_iff.mp hA_part.1
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ∈ A m := fun n ↦ mem_iUnion.mp (hA_part.2 ▸ mem_univ n)
  let m : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hm_mem : ∀ n : ℕ, n ∈ A (m n) := fun n ↦ Nat.find_spec (hex n)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((m n : ℝ) + 1)
  rw [tendstoIdealQuasiNormal_iff]
  refine ⟨ε, fun _ ↦ by positivity, ?_, fun x ↦ ?_⟩
  · rw [idealTendstoZero_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine J.lower ?_ (biUnion_mem_ideal (Finset.range N) fun k _ ↦ hA_hat.1 k)
    intro n hn
    change |ε n| ≥ δ at hn
    rw [abs_of_pos (by positivity)] at hn
    have hm_lt : m n < N := by
      by_contra! hNm
      have hle : ε n ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNm 1)
      linarith
    exact mem_biUnion (Finset.mem_range.mpr hm_lt) (hm_mem n)
  · refine J.lower ?_ (J.sup_mem (hA_hat.1 0) (hAx (E x) ⟨x, rfl⟩))
    intro n hn
    change ε n ≤ |f n x| at hn
    rcases eq_or_ne (m n) 0 with h0 | hne
    · left; exact h0 ▸ hm_mem n
    · right
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hε : ε n = 1 / ((r : ℝ) + 2) := by
        dsimp only [ε]; rw [hr, Nat.cast_succ]; ring
      have hnr : n ∈ M x r := by change 1 / ((r : ℝ) + 2) ≤ |f n x|; rwa [← hε]
      rw [← hE_union x r] at hnr
      exact mem_iUnion.mpr ⟨r, by simpa [hr] using hm_mem n, hnr⟩

/-- `Type 0` specialization of `thm_pointwise_implies_quasiNormal_of_card_lt`. -/
theorem thm_pointwise_implies_quasiNormal_of_card_lt' {X : Type}
    {I J : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{0}) < bSubS J J I)
    (hf : TendstoIdealPointwise I f) : TendstoIdealQuasiNormal J f :=
  thm_pointwise_implies_quasiNormal_of_card_lt (X := X) (by simpa [Cardinal.lift_id] using hcard) hf

/-- **Theorem 4.3(2)(a → b)** (`thm:quasinormal-implies-sigma-uniform:necessary-condition`):
if $|X| < \mathrm{add}_\omega(\mathcal{J}, \mathcal{K})$, then $\mathcal{J}$-quasi-normal
convergence implies $\mathcal{K}$-$\sigma$-uniform convergence on `X`. -/
theorem thm_quasiNormal_implies_sigmaUniform_of_card_lt {X : Type u}
    {J K : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{u}) < (addOmega J K).map Cardinal.lift.{u, 0})
    (hf : TendstoIdealQuasiNormal J f) : TendstoIdealSigmaUniform K f := by
  classical
  rcases isEmpty_or_nonempty X with hemp | _
  · rw [tendstoIdealSigmaUniform_iff]
    exact ⟨fun _ ↦ ∅, by ext x; exact isEmptyElim x, fun _ _ _ ↦ by simpa using K.bot_mem⟩
  · have hJK : J ≤ K := by
      by_contra hnot
      have hnot' : ∃ E₀ ∈ J, E₀ ∉ K := by
        by_contra h'; push Not at h'; exact hnot fun _ hE ↦ h' _ hE
      obtain ⟨E₀, hE₀J, hE₀K⟩ := hnot'
      have hadd_le : addOmega J K ≤ 1 := by
        rw [addOmega_def]
        have hmem : (#({E₀} : Set (Set ℕ)) : WithTop Cardinal.{0}) ∈
            {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set (Set ℕ))
              (_ : 𝒜 ⊆ (J : Set (Set ℕ)) ∧
                ∀ B : ℕ → Set ℕ, (∀ n : ℕ, B n ∈ K) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)} :=
          ⟨{E₀}, ⟨by rintro _ rfl; exact hE₀J,
            fun B hB ↦ ⟨E₀, rfl, fun n hsub ↦ hE₀K (K.lower hsub (hB n))⟩⟩, rfl⟩
        simpa using sInf_le hmem
      have h1_le : (1 : WithTop Cardinal.{u}) ≤ (#X : WithTop Cardinal.{u}) := by
        rw [← WithTop.coe_one, WithTop.coe_le_coe, Cardinal.one_le_iff_ne_zero]
        exact Cardinal.mk_ne_zero X
      have hle_map : (addOmega J K).map Cardinal.lift.{u, 0} ≤ (1 : WithTop Cardinal.{u}) := by
        simpa [WithTop.map_one] using
          (WithTop.map_le_iff Cardinal.lift.{u, 0} (fun {_ _} ↦ Cardinal.lift_le)).mpr hadd_le
      exact not_lt_of_ge (le_trans hle_map h1_le) hcard
    obtain ⟨ε, hpos, hlim, hdom⟩ := tendstoIdealQuasiNormal_iff.mp hf
    let E : X → Set ℕ := fun x ↦ {n : ℕ | |f n x| ≥ ε n}
    rw [addOmega_def] at hcard
    have hnot := exists_of_card_lt_sInf E hdom hcard
    push Not at hnot
    obtain ⟨B, hBK, hBx⟩ := hnot
    let Xk : ℕ → Set X := fun k ↦ {x : X | E x ⊆ B k}
    rw [tendstoIdealSigmaUniform_iff]
    refine ⟨Xk, ?_, fun k δ hδ ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      exact hBx (E x) ⟨x, rfl⟩
    · have hC : {n : ℕ | |ε n| ≥ δ} ∈ K := hJK (idealTendstoZero_iff.mp hlim δ hδ)
      refine K.lower ?_ (K.sup_mem (hBK k) hC)
      rintro n ⟨x, hxXk, hge⟩
      by_cases hεn : |ε n| ≥ δ
      · exact Or.inr hεn
      · left
        have hlt : ε n < δ := by rwa [abs_of_pos (hpos n), not_le] at hεn
        exact hxXk (le_trans hlt.le hge)

/-- `Type 0` specialization of `thm_quasiNormal_implies_sigmaUniform_of_card_lt`. -/
theorem thm_quasiNormal_implies_sigmaUniform_of_card_lt' {X : Type}
    {J K : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{0}) < addOmega J K)
    (hf : TendstoIdealQuasiNormal J f) : TendstoIdealSigmaUniform K f :=
  thm_quasiNormal_implies_sigmaUniform_of_card_lt (X := X)
    (by simpa [Cardinal.lift_id] using hcard) hf

/-- **Theorem 4.3(3)(a → b)** (`thm:pointwise-implies-sigma-uniform:necessary-condition`):
if $|X| < \mathfrak{b}_\sigma(\mathcal{I}, \mathcal{K})$, then $\mathcal{I}$-pointwise
convergence implies $\mathcal{K}$-$\sigma$-uniform convergence on `X`. -/
theorem thm_pointwise_implies_sigmaUniform_of_card_lt {X : Type u}
    {I K : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{u}) < (bSigma I K).map Cardinal.lift.{u, 0})
    (hf : TendstoIdealPointwise I f) : TendstoIdealSigmaUniform K f := by
  classical
  let E : X → ℕ → Set ℕ := fun x k ↦ {n : ℕ | |f n x| ≥ 1 / ((k : ℝ) + 1)}
  have hE_mono : ∀ x, E x ∈ monoI I := fun x ↦ mem_monoI_iff.mpr
    ⟨fun k ↦ tendstoIdealPointwise_iff.mp hf x (1 / ((k : ℝ) + 1)) (by positivity),
      fun k _ hn ↦ le_trans (show (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) from
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hn⟩
  rw [bSigma_def] at hcard
  have hnot := exists_of_card_lt_sInf E hE_mono hcard
  push Not at hnot
  obtain ⟨A, hAK, hAx⟩ := hnot
  have hAK' := mem_monoI_iff_monotone.mp hAK
  let Xm : ℕ → Set X := fun m ↦ {x : X | ∀ k ≥ m, E x k ⊆ A k}
  rw [tendstoIdealSigmaUniform_iff]
  refine ⟨Xm, ?_, fun m δ hδ ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact exists_forall_ge_of_finite_compl (hAx (E x) ⟨x, rfl⟩)
  · obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
    let k := max m k₀
    refine K.lower ?_ (hAK'.1 k)
    rintro n ⟨x, hxm, hge⟩
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right m k₀) 1)
    exact hxm k (le_max_left m k₀) (le_trans (le_trans h1 hk₀.le) hge)

/-- `Type 0` specialization of `thm_pointwise_implies_sigmaUniform_of_card_lt`. -/
theorem thm_pointwise_implies_sigmaUniform_of_card_lt' {X : Type}
    {I K : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ}
    (hcard : (#X : WithTop Cardinal.{0}) < bSigma I K)
    (hf : TendstoIdealPointwise I f) : TendstoIdealSigmaUniform K f :=
  thm_pointwise_implies_sigmaUniform_of_card_lt (X := X)
    (by simpa [Cardinal.lift_id] using hcard) hf

/-- **Theorem 4.3(1)(b → c)**: if $\mathcal{I}$-pointwise convergence implies
$\mathcal{J}$-quasi-normal convergence on $\mathcal{C}(X)$ for nonempty $X$, then
$\mathcal{I} \subseteq \mathcal{J}$. -/
theorem le_of_pointwise_implies_quasiNormal {X : Type u} [TopologicalSpace X] [Nonempty X]
    {I J : Order.Ideal (Set ℕ)}
    (h : ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealQuasiNormal J f) : I ≤ J := by
  intro A hA
  have hqn := h (indSeq fun _ ↦ A) (continuous_indSeq_const A)
    (tendstoIdealPointwise_indSeq fun _ ↦ hA)
  obtain ⟨ε, _, hlim, hdom⟩ := tendstoIdealQuasiNormal_iff.mp hqn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine J.lower ?_ (J.sup_mem (hdom x₀) (idealTendstoZero_iff.mp hlim (1 / 2) (by norm_num)))
  intro n hnA
  by_cases hε : |ε n| ≥ 1 / 2
  · exact Or.inr hε
  · left
    change ε n ≤ |indSeq (fun _ ↦ A) n x₀|
    rw [indSeq_eq_one hnA, abs_one]
    linarith [not_le.mp hε, le_abs_self (ε n)]

/-- **Theorem 4.3(2)(b → c)**: if $\mathcal{J}$-quasi-normal convergence implies
$\mathcal{K}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$ for nonempty $X$ and a free
ideal $\mathcal{J}$, then $\mathcal{J} \subseteq \mathcal{K}$. -/
theorem le_of_quasiNormal_implies_sigmaUniform {X : Type u} [TopologicalSpace X] [Nonempty X]
    {J K : Order.Ideal (Set ℕ)}
    (h : ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealQuasiNormal J f → TendstoIdealSigmaUniform K f) [J.IsFree] : J ≤ K := fun A hA ↦
  mem_ideal_of_sigmaUniform_constIndSeq
    (h (indSeq fun _ ↦ A) (continuous_indSeq_const A) (tendstoIdealQuasiNormal_indSeq fun _ ↦ hA))

/-- **Theorem 4.3(3)(b → c)**: if $\mathcal{I}$-pointwise convergence implies
$\mathcal{K}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$ for nonempty $X$, then
$\mathcal{I} \subseteq \mathcal{K}$. -/
theorem le_of_pointwise_implies_sigmaUniform {X : Type u} [TopologicalSpace X] [Nonempty X]
    {I K : Order.Ideal (Set ℕ)}
    (h : ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealSigmaUniform K f) : I ≤ K := fun A hA ↦
  mem_ideal_of_sigmaUniform_constIndSeq
    (h (indSeq fun _ ↦ A) (continuous_indSeq_const A) (tendstoIdealPointwise_indSeq fun _ ↦ hA))

/-- **Theorem 4.3(1)** (`thm:pointwise-implies-quasinormal:necessary-condition`):
for ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ and nonempty $X$, each of
$|X| < \mathfrak{b}_s(\mathcal{J}, \mathcal{J}, \mathcal{I})$,
$(\mathcal{I}\text{-p} \Rightarrow \mathcal{J}\text{-qn})$ on $\mathcal{C}(X)$, and
$\mathcal{I} \subseteq \mathcal{J}$ implies the next. -/
theorem thm_pointwise_implies_quasiNormal_necessary {X : Type u} [TopologicalSpace X] [Nonempty X]
    {I J : Order.Ideal (Set ℕ)} :
    ((#X : WithTop Cardinal.{u}) < (bSubS J J I).map Cardinal.lift.{u, 0} →
      ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealPointwise I f → TendstoIdealQuasiNormal J f) ∧
    ((∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealQuasiNormal J f) → I ≤ J) :=
  ⟨fun hcard _ _ hf ↦ thm_pointwise_implies_quasiNormal_of_card_lt hcard hf,
    le_of_pointwise_implies_quasiNormal⟩

/-- **Theorem 4.3(2)** (`thm:quasinormal-implies-sigma-uniform:necessary-condition`):
for ideals $\mathcal{J}, \mathcal{K}$ on $\mathbb{N}$ with $\mathcal{J}$ free and nonempty $X$,
each of $|X| < \mathrm{add}_\omega(\mathcal{J}, \mathcal{K})$,
$(\mathcal{J}\text{-qn} \Rightarrow \mathcal{K}\text{-}\sigma\text{-u})$ on $\mathcal{C}(X)$,
and $\mathcal{J} \subseteq \mathcal{K}$ implies the next. -/
theorem thm_quasiNormal_implies_sigmaUniform_necessary {X : Type u} [TopologicalSpace X]
    [Nonempty X] (J K : Order.Ideal (Set ℕ)) [J.IsFree] :
    ((#X : WithTop Cardinal.{u}) < (addOmega J K).map Cardinal.lift.{u, 0} →
      ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealQuasiNormal J f → TendstoIdealSigmaUniform K f) ∧
    ((∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealQuasiNormal J f → TendstoIdealSigmaUniform K f) → J ≤ K) :=
  ⟨fun hcard _ _ hf ↦ thm_quasiNormal_implies_sigmaUniform_of_card_lt hcard hf,
    fun h ↦ le_of_quasiNormal_implies_sigmaUniform h⟩

/-- **Theorem 4.3(3)** (`thm:pointwise-implies-sigma-uniform:necessary-condition`):
for ideals $\mathcal{I}, \mathcal{K}$ on $\mathbb{N}$ and nonempty $X$, each of
$|X| < \mathfrak{b}_\sigma(\mathcal{I}, \mathcal{K})$,
$(\mathcal{I}\text{-p} \Rightarrow \mathcal{K}\text{-}\sigma\text{-u})$ on $\mathcal{C}(X)$, and
$\mathcal{I} \subseteq \mathcal{K}$ implies the next. -/
theorem thm_pointwise_implies_sigmaUniform_necessary {X : Type u} [TopologicalSpace X] [Nonempty X]
    {I K : Order.Ideal (Set ℕ)} :
    ((#X : WithTop Cardinal.{u}) < (bSigma I K).map Cardinal.lift.{u, 0} →
      ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealPointwise I f → TendstoIdealSigmaUniform K f) ∧
    ((∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealSigmaUniform K f) → I ≤ K) :=
  ⟨fun hcard _ _ hf ↦ thm_pointwise_implies_sigmaUniform_of_card_lt hcard hf,
    le_of_pointwise_implies_sigmaUniform⟩

end Theorem43

/-! ### 2. Corollary 4.4 (`paper.tex:966-974`) -/

section Corollary44

private theorem tendstoIdealPointwise_of_isEmpty {ι X : Type*} [IsEmpty X]
    (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : TendstoIdealPointwise I f := by
  rw [tendstoIdealPointwise_iff]; intro x; exact isEmptyElim x

private theorem tendstoIdealUniform_of_isEmpty {ι X : Type*} [IsEmpty X]
    (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : TendstoIdealUniform I f := by
  rw [tendstoIdealUniform_iff]; intro ε _
  have hemp : {i : ι | ∃ x : X, |f i x| ≥ ε} = ∅ := by ext i; simp
  rw [hemp]; exact I.bot_mem

private theorem nonConv_eq_one_of_not_inConvClass_punit
    {α β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop}
    (hα : ∀ (X : Type) [IsEmpty X] (f : ℕ → X → ℝ), α f)
    (hβ : ∀ (X : Type) [IsEmpty X] (f : ℕ → X → ℝ), β f)
    (hpunit : ¬ InConvClass PUnit α β) :
    nonConv α β = 1 := by
  apply le_antisymm
  · simpa [Cardinal.mk_punit] using nonConv_le_of_not_inConvClass (α := α) (β := β) PUnit hpunit
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    by_cases hne : Nonempty X
    · exact_mod_cast Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)
    · have : IsEmpty X := not_nonempty_iff.mp hne
      let _ := htop
      exact (hnot (inConvClass_iff.mpr
        ⟨ht4, fun f _ ↦ ⟨fun _ ↦ hβ X f, fun _ ↦ hα X f⟩⟩)).elim

/-- **Corollary 4.4**: for distinct free ideals $\mathcal{I} \neq \mathcal{J}$ on $\mathbb{N}$,
$\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{J}\text{-}\sigma\text{-u}) =
\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{J}\text{-qn}) =
\mathrm{non}(\mathcal{I}\text{-qn}, \mathcal{J}\text{-}\sigma\text{-u}) = 1$. -/
theorem cor_nonConv_ne_ideal_eq_one {I J : Order.Ideal (Set ℕ)}
    (hIJ : I ≠ J) [I.IsFree] [J.IsFree] :
    nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform J) = 1 ∧
    nonConv (TendstoIdealPointwise I) (TendstoIdealQuasiNormal J) = 1 ∧
    nonConv (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform J) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ ↦ tendstoIdealPointwise_of_isEmpty I)
      (fun X _ f ↦ (tendstoIdealUniform_of_isEmpty J f).tendstoIdealSigmaUniform) fun h ↦ ?_
    have hconv := (inConvClass_iff.mp h).2
    exact hIJ (le_antisymm
      (le_of_pointwise_implies_sigmaUniform (X := PUnit) fun f hc hf ↦ (hconv f hc).mp hf)
      ((sigmaUniform_implies_pointwise_iff_le (X := PUnit) J I).mp
        fun f hc hf ↦ (hconv f hc).mpr hf))
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ ↦ tendstoIdealPointwise_of_isEmpty I)
      (fun X _ f ↦
        (tendstoIdealUniform_of_isEmpty J f).tendstoIdealSigmaUniform.tendstoIdealQuasiNormal)
      fun h ↦ ?_
    have hconv := (inConvClass_iff.mp h).2
    exact hIJ (le_antisymm
      (le_of_pointwise_implies_quasiNormal (X := PUnit) fun f hc hf ↦ (hconv f hc).mp hf)
      ((quasiNormal_implies_pointwise_iff_le (X := PUnit) J I).mp
        fun f hc hf ↦ (hconv f hc).mpr hf))
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ f ↦
        (tendstoIdealUniform_of_isEmpty I f).tendstoIdealSigmaUniform.tendstoIdealQuasiNormal)
      (fun X _ f ↦ (tendstoIdealUniform_of_isEmpty J f).tendstoIdealSigmaUniform) fun h ↦ ?_
    have hconv := (inConvClass_iff.mp h).2
    exact hIJ (le_antisymm
      (le_of_quasiNormal_implies_sigmaUniform (X := PUnit) fun f hc hf ↦ (hconv f hc).mp hf)
      ((sigmaUniform_implies_quasiNormal_iff_le (X := PUnit) J I).mp
        fun f hc hf ↦ (hconv f hc).mpr hf))

end Corollary44

/-! ### 3. Proposition 4.5 (`paper.tex:977-1039`) -/

section Proposition45

/-- **Proposition 4.5(1)** (`prop:quasinormal-convergence:restriction-to-less-than-bs-sets`):
if $X = \bigcup_{\alpha \in \iota} X_\alpha$ with $|\iota| < \mathfrak{b}_s(\mathcal{I})$ and
$f_n \restriction X_\alpha \xrightarrow{\mathcal{I}\text{-qn}} 0$ for each $\alpha$, then
$f_n \xrightarrow{\mathcal{I}\text{-qn}} 0$. -/
theorem prop_quasiNormal_iUnion_of_card_lt_bSubSOne {X : Type v} {ι : Type u}
    {I : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ} {X_ : ι → Set X}
    (hcov : (⋃ α : ι, X_ α) = Set.univ)
    (hcard : (#ι : WithTop Cardinal.{u}) < (bSubSOne I).map Cardinal.lift.{u, 0})
    (hqn : ∀ α : ι, TendstoIdealQuasiNormal I (seqRestrict f (X_ α))) [I.IsFree] :
    TendstoIdealQuasiNormal I f := by
  classical
  rcases isEmpty_or_nonempty ι with hemp | _
  · have : IsEmpty X := ⟨fun x ↦
      let ⟨α, _⟩ := mem_iUnion.mp (hcov ▸ mem_univ x); hemp.false α⟩
    exact tendstoIdealQuasiNormal_iff.mpr ⟨_, fun _ ↦ by positivity,
      idealTendstoZero_recip, fun x ↦ isEmptyElim x⟩
  · choose εα hεα_pos hεα_lim hεα_dom using fun α : ι ↦ tendstoIdealQuasiNormal_iff.mp (hqn α)
    let φ : ℕ → ι → ℝ := fun n α ↦ εα α n
    have hφ_pt : TendstoIdealPointwise I φ :=
      tendstoIdealPointwise_iff.mpr fun α δ hδ ↦ idealTendstoZero_iff.mp (hεα_lim α) δ hδ
    obtain ⟨ε, hε_pos, hε_lim, hε_dom⟩ := tendstoIdealQuasiNormal_iff.mp
      (thm_pointwise_implies_quasiNormal_of_card_lt (by simpa [bSubSOne_def] using hcard) hφ_pt)
    rw [tendstoIdealQuasiNormal_iff]
    refine ⟨ε, hε_pos, hε_lim, fun x ↦ ?_⟩
    obtain ⟨α, hxα⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    refine I.lower ?_ (I.sup_mem (hεα_dom α ⟨x, hxα⟩) (hε_dom α))
    intro n hn
    change ε n ≤ |f n x| at hn
    by_cases hcmp : εα α n ≥ ε n
    · right
      change ε n ≤ |φ n α|
      rwa [abs_of_pos (hεα_pos α n)]
    · left
      change εα α n ≤ |seqRestrict f (X_ α) n ⟨x, hxα⟩|
      rw [seqRestrict_apply]
      exact le_trans (not_le.mp hcmp).le hn

/-- `Type 0` index specialization of `prop_quasiNormal_iUnion_of_card_lt_bSubSOne`. -/
theorem prop_quasiNormal_iUnion_of_card_lt_bSubSOne' {X : Type v} {ι : Type}
    {I : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ} {X_ : ι → Set X}
    (hcov : (⋃ α : ι, X_ α) = Set.univ)
    (hcard : (#ι : WithTop Cardinal.{0}) < bSubSOne I)
    (hqn : ∀ α : ι, TendstoIdealQuasiNormal I (seqRestrict f (X_ α))) [I.IsFree] :
    TendstoIdealQuasiNormal I f :=
  prop_quasiNormal_iUnion_of_card_lt_bSubSOne hcov (by simpa [Cardinal.lift_id] using hcard) hqn

/-- **Proposition 4.5(2)** (`prop:sigma-uniform-convergence:restriction-to-less-than-bsigma-sets`):
if $X = \bigcup_{\alpha \in \iota} X_\alpha$ with $|\iota| < \mathfrak{b}_\sigma(\mathcal{I})$
and $f_n \restriction X_\alpha \xrightarrow{\mathcal{I}\text{-}\sigma\text{-u}} 0$ for each
$\alpha$, then $f_n \xrightarrow{\mathcal{I}\text{-}\sigma\text{-u}} 0$. -/
theorem prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne {X : Type v} {ι : Type u}
    {I : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ} {X_ : ι → Set X}
    (hcov : (⋃ α : ι, X_ α) = Set.univ)
    (hcard : (#ι : WithTop Cardinal.{u}) < (bSigmaOne I).map Cardinal.lift.{u, 0})
    (hsu : ∀ α : ι, TendstoIdealSigmaUniform I (seqRestrict f (X_ α))) :
    TendstoIdealSigmaUniform I f := by
  classical
  choose Y hYcov hYunif using fun α : ι ↦ tendstoIdealSigmaUniform_iff.mp (hsu α)
  let Z : ι × ℕ → Set X := fun p ↦ {x : X | ∃ hx : x ∈ X_ p.1, ⟨x, hx⟩ ∈ Y p.1 p.2}
  have hZcov : (⋃ p : ι × ℕ, Z p) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨α, hxα⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hYcov α ▸ mem_univ (⟨x, hxα⟩ : X_ α))
    exact ⟨(α, m), hxα, hm⟩
  have hZunif : ∀ p : ι × ℕ, TendstoIdealUniformOn I f (Z p) := by
    intro ⟨α, m⟩
    rw [tendstoIdealUniformOn_iff]
    intro δ hδ
    refine I.lower ?_ (hYunif α m δ hδ)
    rintro n ⟨x, ⟨hxα, hy⟩, hge⟩
    exact ⟨⟨x, hxα⟩, hy, by simpa [seqRestrict_apply] using hge⟩
  rcases finite_or_infinite ι with hfin | hinf
  · rcases isEmpty_or_nonempty ι with hemp | _
    · have : IsEmpty X := ⟨fun x ↦
        let ⟨α, _⟩ := mem_iUnion.mp (hcov ▸ mem_univ x); hemp.false α⟩
      rw [tendstoIdealSigmaUniform_iff]
      exact ⟨fun _ ↦ ∅, by ext x; exact isEmptyElim x, fun _ _ _ ↦ by simpa using I.bot_mem⟩
    · obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
      rw [tendstoIdealSigmaUniform_iff]
      refine ⟨fun k ↦ Z (g k), ?_, fun k δ hδ ↦ tendstoIdealUniformOn_iff.mp (hZunif (g k)) δ hδ⟩
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hZcov ▸ mem_univ x)
      obtain ⟨k, rfl⟩ := hg p
      exact ⟨k, hp⟩
  · have hprod_card : #(ι × ℕ) = #ι := by
      rw [Cardinal.mk_prod]
      simp [Cardinal.lift_aleph0, Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk ι)]
    have hprod_lt : (#(ι × ℕ) : WithTop Cardinal.{u}) < (bSigma I I).map Cardinal.lift.{u, 0} := by
      simpa [hprod_card, bSigmaOne_def] using hcard
    let A : ι × ℕ → ℕ → Set ℕ := fun p k ↦ {n : ℕ | ∃ x ∈ Z p, |f n x| ≥ 1 / ((k : ℝ) + 1)}
    have hA_mono : ∀ p, A p ∈ monoI I := fun p ↦ mem_monoI_iff.mpr
      ⟨fun k ↦ tendstoIdealUniformOn_iff.mp (hZunif p) (1 / ((k : ℝ) + 1)) (by positivity),
        fun k _ ⟨x, hxp, hge⟩ ↦ ⟨x, hxp,
          le_trans (show (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) from
            one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hge⟩⟩
    rw [bSigma_def] at hprod_lt
    have hnot := exists_of_card_lt_sInf A hA_mono hprod_lt
    push Not at hnot
    obtain ⟨B, hBI, hBp⟩ := hnot
    have hBI' := mem_monoI_iff_monotone.mp hBI
    choose kp hkp using fun p : ι × ℕ ↦ exists_forall_ge_of_finite_compl (hBp (A p) ⟨p, rfl⟩)
    let W : ℕ → Set X := fun k ↦ ⋃ p ∈ {p : ι × ℕ | kp p = k}, Z p
    rw [tendstoIdealSigmaUniform_iff]
    refine ⟨W, ?_, fun k δ hδ ↦ ?_⟩
    · ext x
      simp only [W, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hZcov ▸ mem_univ x)
      exact ⟨kp p, p, rfl, hp⟩
    · obtain ⟨i₀, hi₀⟩ := exists_nat_one_div_lt hδ
      let i := max k i₀
      refine I.lower ?_ (hBI'.1 i)
      rintro n ⟨x, hxW, hge⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxW
      have hle1 : 1 / ((i : ℝ) + 1) ≤ 1 / ((i₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right k i₀) 1)
      exact hkp p i (hp ▸ le_max_left k i₀) ⟨x, hxp, le_trans (le_trans hle1 hi₀.le) hge⟩

/-- `Type 0` index specialization of `prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne`. -/
theorem prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne' {X : Type v} {ι : Type}
    {I : Order.Ideal (Set ℕ)} {f : ℕ → X → ℝ} {X_ : ι → Set X}
    (hcov : (⋃ α : ι, X_ α) = Set.univ)
    (hcard : (#ι : WithTop Cardinal.{0}) < bSigmaOne I)
    (hsu : ∀ α : ι, TendstoIdealSigmaUniform I (seqRestrict f (X_ α))) :
    TendstoIdealSigmaUniform I f :=
  prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne hcov (by simpa [Cardinal.lift_id] using hcard) hsu

end Proposition45

/-! ### 4. Theorem 4.6 (`paper.tex:1044-1160`) -/

section Theorem46

/-- **Theorem 4.6(1)**
(`thm:pointwise-implies-quasinormal:sufficient-condition-for-discrete-space`):
on a discrete space $X$, $\mathcal{I}$-pointwise convergence implies $\mathcal{J}$-quasi-normal
convergence on $\mathcal{C}(X)$ iff $|X| < \mathfrak{b}_s(\mathcal{J}, \mathcal{J}, \mathcal{I})$.
-/
theorem thm_discrete_pointwise_implies_quasiNormal_iff {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (I J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealQuasiNormal J f) ↔
      (#X : WithTop Cardinal.{u}) < (bSubS J J I).map Cardinal.lift.{u, 0} := by
  classical
  refine ⟨fun himp ↦ ?_, fun hcard _ _ hf ↦
    thm_pointwise_implies_quasiNormal_of_card_lt hcard hf⟩
  by_contra hnot
  rw [bSubS_def] at hnot
  obtain ⟨ℰ, ⟨hℰsub, hℰwit⟩, hℰle⟩ := exists_witness_of_not_card_lt_sInf hnot
  have hpart0 : (fun n : ℕ ↦ ({n} : Set ℕ)) ∈ partI J := by
    rw [mem_partI_iff, mem_hatPI_iff]
    exact ⟨⟨fun n ↦ hJ.singleton_mem n, fun _ _ hij ↦ disjoint_singleton.mpr hij⟩,
      by ext n; simp⟩
  obtain ⟨E₀, hE₀, _⟩ := hℰwit _ hpart0
  have : Nonempty ℰ := ⟨⟨E₀, hE₀⟩⟩
  obtain ⟨g, hg⟩ := exists_surj_of_lift_le hℰle
  let E : X → ℕ → Set ℕ := fun x ↦ (g x).1
  let f : ℕ → X → ℝ := recipFind E
  have hf_pt : TendstoIdealPointwise I f :=
    tendstoIdealPointwise_recipFind fun x k ↦ (mem_hatPI_iff.mp (hℰsub (g x).2)).1 k
  obtain ⟨ε, hε_pos, hε_lim, hε_dom⟩ := tendstoIdealQuasiNormal_iff.mp
    (himp f (fun _ ↦ continuous_of_discreteTopology) hf_pt)
  let A : ℕ → Set ℕ := fun m ↦ match m with
    | 0 => {n : ℕ | 1 ≤ ε n}
    | m + 1 => {n : ℕ | 1 / ((m : ℝ) + 2) ≤ ε n ∧ ε n < 1 / ((m : ℝ) + 1)}
  have hA_part : A ∈ partI J := by
    rw [mem_partI_iff, mem_hatPI_iff]
    refine ⟨⟨fun m ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · cases m with
      | zero =>
        refine J.lower (fun n hn ↦ ?_) (idealTendstoZero_iff.mp hε_lim 1 zero_lt_one)
        change 1 ≤ |ε n|; rwa [abs_of_pos (hε_pos n)]
      | succ m =>
        refine J.lower (fun n hn ↦ ?_)
          (idealTendstoZero_iff.mp hε_lim (1 / ((m : ℝ) + 2)) (by positivity))
        change 1 / ((m : ℝ) + 2) ≤ |ε n|; rw [abs_of_pos (hε_pos n)]; exact hn.1
    · have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (A a) (A b) := by
        intro a b hab
        rw [Set.disjoint_left]
        intro n hna hnb
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        cases a with
        | zero =>
          have h3 : 1 / ((b' : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [show (1 : ℝ) ≤ ε n from hna, hnb.2]
        | succ a' =>
          have h3 : 1 / ((b' : ℝ) + 1) ≤ 1 / ((a' : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by omega : a' + 2 ≤ b' + 1))
          linarith [hna.1, hnb.2]
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt_disj h
      · exact (hlt_disj h).symm
    · ext n
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases h1 : 1 ≤ ε n
      · exact ⟨0, h1⟩
      · have hlt1 : ε n < 1 := not_le.mp h1
        have hex : ∃ m : ℕ, 1 / ((m : ℝ) + 2) ≤ ε n := by
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hε_pos n)
          exact ⟨m, le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hm.le⟩
        refine ⟨Nat.find hex + 1, Nat.find_spec hex, ?_⟩
        cases hm : Nat.find hex with
        | zero => simpa using hlt1
        | succ r =>
          have hmin : ε n < 1 / ((r : ℝ) + 2) :=
            not_le.mp (Nat.find_min hex (show r < Nat.find hex by omega))
          convert hmin using 2; push_cast; ring
  obtain ⟨E', hE', hE'_notJ⟩ := hℰwit A hA_part
  obtain ⟨x, hx⟩ := hg ⟨E', hE'⟩
  have hEx : E x = E' := congrArg Subtype.val hx
  refine hE'_notJ (J.lower ?_ (hε_dom x))
  rintro n hn
  obtain ⟨m, hmA, hnk⟩ := mem_iUnion.mp hn
  obtain ⟨k, hkm, hnk⟩ := mem_iUnion₂.mp hnk
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
  exact le_trans hmA.2.le (le_trans h1 (recipFind_ge_of_mem (hEx ▸ hnk)))

/-- `Type 0` specialization of `thm_discrete_pointwise_implies_quasiNormal_iff`. -/
theorem thm_discrete_pointwise_implies_quasiNormal_iff_lt {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] (I J : Order.Ideal (Set ℕ)) [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealQuasiNormal J f) ↔
      (#X : WithTop Cardinal.{0}) < bSubS J J I := by
  simpa [Cardinal.lift_id] using
    (thm_discrete_pointwise_implies_quasiNormal_iff (X := X) I J)

/-- **Theorem 4.6(2)**
(`thm:pointwise-implies-sigma-uniform:sufficient-condition-for-discrete-space`):
on a discrete space $X$, $\mathcal{I}$-pointwise convergence implies
$\mathcal{K}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$ iff $|X| <
\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{K})$. -/
theorem thm_discrete_pointwise_implies_sigmaUniform_iff {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] {I K : Order.Ideal (Set ℕ)} :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealSigmaUniform K f) ↔
      (#X : WithTop Cardinal.{u}) < (bSigma I K).map Cardinal.lift.{u, 0} := by
  classical
  refine ⟨fun himp ↦ ?_, fun hcard _ _ hf ↦
    thm_pointwise_implies_sigmaUniform_of_card_lt hcard hf⟩
  by_contra hnot
  rw [bSigma_def] at hnot
  obtain ⟨ℰ, ⟨hℰsub, hℰwit⟩, hℰle⟩ := exists_witness_of_not_card_lt_sInf hnot
  have hmono0 : (fun _ : ℕ ↦ (∅ : Set ℕ)) ∈ monoI K :=
    mem_monoI_iff.mpr ⟨fun _ ↦ K.bot_mem, fun _ ↦ Subset.rfl⟩
  obtain ⟨E₀, hE₀, _⟩ := hℰwit _ hmono0
  have : Nonempty ℰ := ⟨⟨E₀, hE₀⟩⟩
  obtain ⟨g, hg⟩ := exists_surj_of_lift_le hℰle
  let E : X → ℕ → Set ℕ := fun x ↦ (g x).1
  let f : ℕ → X → ℝ := recipFind E
  have hf_pt : TendstoIdealPointwise I f :=
    tendstoIdealPointwise_recipFind fun x k ↦ (mem_monoI_iff.mp (hℰsub (g x).2)).1 k
  obtain ⟨Xm, hcov, hunif⟩ := tendstoIdealSigmaUniform_iff.mp
    (himp f (fun _ ↦ continuous_of_discreteTopology) hf_pt)
  let B : ℕ → ℕ → Set ℕ := fun m k ↦ {n : ℕ | ∃ x ∈ Xm m, |f n x| ≥ 1 / ((k : ℝ) + 1)}
  let A : ℕ → Set ℕ := fun k ↦ ⋃ m ∈ Finset.range (k + 1), B m k
  have hA_mono : A ∈ monoI K := by
    rw [mem_monoI_iff]
    refine ⟨fun k ↦ biUnion_mem_ideal (Finset.range (k + 1)) fun m _ ↦
        hunif m (1 / ((k : ℝ) + 1)) (by positivity),
      fun k n hn ↦ ?_⟩
    obtain ⟨m, hm, x, hxm, hge⟩ := mem_iUnion₂.mp hn
    have hle : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
      ⟨x, hxm, le_trans hle hge⟩
  obtain ⟨E', hE', hE'_inf⟩ := hℰwit A hA_mono
  obtain ⟨x, hx⟩ := hg ⟨E', hE'⟩
  have hEx : E x = E' := congrArg Subtype.val hx
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  refine hE'_inf ((Set.finite_lt_nat m).subset fun k hk ↦ ?_)
  change k < m
  by_contra! hmk
  apply hk
  intro n hn
  exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
    ⟨x, hxm, recipFind_ge_of_mem (hEx ▸ hn)⟩

/-- `Type 0` specialization of `thm_discrete_pointwise_implies_sigmaUniform_iff`. -/
theorem thm_discrete_pointwise_implies_sigmaUniform_iff_lt {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] {I K : Order.Ideal (Set ℕ)} :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealPointwise I f → TendstoIdealSigmaUniform K f) ↔
      (#X : WithTop Cardinal.{0}) < bSigma I K := by
  simpa [Cardinal.lift_id] using
    (thm_discrete_pointwise_implies_sigmaUniform_iff (X := X) (I := I) (K := K))

/-- **Theorem 4.6(3)**
(`thm:quasinormal-implies-sigma-uniform:sufficient-condition-for-discrete-space`):
on a discrete space $X$, $\mathcal{J}$-quasi-normal convergence implies
$\mathcal{K}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$ iff $|X| <
\mathrm{add}_\omega(\mathcal{J}, \mathcal{K})$. -/
theorem thm_discrete_quasiNormal_implies_sigmaUniform_iff {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (J K : Order.Ideal (Set ℕ)) [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealQuasiNormal J f → TendstoIdealSigmaUniform K f) ↔
      (#X : WithTop Cardinal.{u}) < (addOmega J K).map Cardinal.lift.{u, 0} := by
  classical
  refine ⟨fun himp ↦ ?_, fun hcard _ _ hf ↦
    thm_quasiNormal_implies_sigmaUniform_of_card_lt hcard hf⟩
  by_contra hnot
  rw [addOmega_def] at hnot
  obtain ⟨𝒜, ⟨h𝒜sub, h𝒜wit⟩, h𝒜le⟩ := exists_witness_of_not_card_lt_sInf hnot
  obtain ⟨A₀, hA₀, _⟩ := h𝒜wit (fun _ ↦ ∅) (fun _ ↦ K.bot_mem)
  have : Nonempty 𝒜 := ⟨⟨A₀, hA₀⟩⟩
  obtain ⟨g, hg⟩ := exists_surj_of_lift_le h𝒜le
  let A : X → Set ℕ := fun x ↦ (g x).1
  let f : ℕ → X → ℝ := indSeq A
  have hf_qn : TendstoIdealQuasiNormal J f :=
    tendstoIdealQuasiNormal_indSeq fun x ↦ h𝒜sub (g x).2
  obtain ⟨Xk, hcov, hunif⟩ := tendstoIdealSigmaUniform_iff.mp
    (himp f (fun _ ↦ continuous_of_discreteTopology) hf_qn)
  let B : ℕ → Set ℕ := fun k ↦ {n : ℕ | ∃ x ∈ Xk k, |f n x| ≥ 1 / 2}
  obtain ⟨A', hA', hA'_not⟩ := h𝒜wit B (fun k ↦ hunif k (1 / 2) (by norm_num))
  obtain ⟨x, hx⟩ := hg ⟨A', hA'⟩
  have hAx : A x = A' := congrArg Subtype.val hx
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  refine hA'_not k fun n hn ↦ ⟨x, hxk, ?_⟩
  rw [show f n x = 1 from indSeq_eq_one (hAx ▸ hn), abs_one]
  norm_num

/-- `Type 0` specialization of `thm_discrete_quasiNormal_implies_sigmaUniform_iff`. -/
theorem thm_discrete_quasiNormal_implies_sigmaUniform_iff_lt {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] (J K : Order.Ideal (Set ℕ)) [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      TendstoIdealQuasiNormal J f → TendstoIdealSigmaUniform K f) ↔
      (#X : WithTop Cardinal.{0}) < addOmega J K := by
  simpa [Cardinal.lift_id] using
    (thm_discrete_quasiNormal_implies_sigmaUniform_iff (X := X) J K)

end Theorem46

/-! ### 5. Corollary 4.7 (`paper.tex:1169-1199`) -/

section Corollary47

private theorem nonConv_le_of_discrete_not {α β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop}
    {c : WithTop Cardinal.{0}}
    (hnot : ∀ κ : Cardinal.{0}, (κ : WithTop Cardinal.{0}) = c →
      ∀ [TopologicalSpace κ.out] [DiscreteTopology κ.out], ¬ InConvClass κ.out α β) :
    nonConv α β ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hne
  · exact le_top
  · obtain ⟨κ, rfl⟩ := WithTop.ne_top_iff_exists.mp hne
    let _ : TopologicalSpace κ.out := ⊥
    have _ : DiscreteTopology κ.out := ⟨rfl⟩
    have _ : T4Space κ.out := inferInstance
    simpa [Cardinal.mk_out] using
      nonConv_le_of_not_inConvClass (α := α) (β := β) κ.out (hnot κ rfl)

private theorem nonConv_eq_of_discrete_iff_lt
    {α β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop} {c : WithTop Cardinal.{0}}
    (hrev : ∀ {X : Type} {f : ℕ → X → ℝ}, β f → α f)
    (himp : ∀ {X : Type}, (#X : WithTop Cardinal.{0}) < c →
      ∀ {f : ℕ → X → ℝ}, α f → β f)
    (hdisc : ∀ (X : Type), (∀ f : ℕ → X → ℝ, α f → β f) →
      (#X : WithTop Cardinal.{0}) < c) :
    nonConv α β = c := by
  apply le_antisymm
  · refine nonConv_le_of_discrete_not fun κ hκ _ _ hconv ↦ ?_
    have h1 := hdisc κ.out fun f hf ↦
      ((inConvClass_iff.mp hconv).2 f fun _ ↦ continuous_of_discreteTopology).mp hf
    rw [Cardinal.mk_out, hκ] at h1
    exact lt_irrefl _ h1
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    by_contra! hlt
    apply hnot
    let _ := htop
    rw [inConvClass_iff]
    exact ⟨ht4, fun f _ ↦ ⟨himp hlt, hrev⟩⟩

/-- **Corollary 4.7(1)** (`cor:pointwise-versus-sigma-uniform:non`):
for any free ideal $\mathcal{I}$ on $\mathbb{N}$,
$\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u}) =
\mathfrak{b}_\sigma(\mathcal{I})$. -/
theorem cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) = bSigmaOne I :=
  nonConv_eq_of_discrete_iff_lt
    (fun hf ↦ hf.tendstoIdealQuasiNormal.tendstoIdealPointwise)
    (fun hlt _ hf ↦
      thm_pointwise_implies_sigmaUniform_of_card_lt' (by simpa [bSigmaOne_def] using hlt) hf)
    (fun X h ↦ by
      let _ : TopologicalSpace X := ⊥
      have _ : DiscreteTopology X := ⟨rfl⟩
      simpa [bSigmaOne_def] using
        (thm_discrete_pointwise_implies_sigmaUniform_iff_lt (X := X) (I := I) (K := I)).mp
          fun f _ hf ↦ h f hf)

/-- **Corollary 4.7(2)** (`cor:pointwise-versus-quasinormal:non`):
for any free ideal $\mathcal{I}$ on $\mathbb{N}$,
$\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn}) = \mathfrak{b}_s(\mathcal{I})$. -/
theorem cor_nonConv_pointwise_quasiNormal_eq_bSubSOne (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    nonConv (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) = bSubSOne I :=
  nonConv_eq_of_discrete_iff_lt
    (fun hf ↦ hf.tendstoIdealPointwise)
    (fun hlt _ hf ↦
      thm_pointwise_implies_quasiNormal_of_card_lt' (by simpa [bSubSOne_def] using hlt) hf)
    (fun X h ↦ by
      let _ : TopologicalSpace X := ⊥
      have _ : DiscreteTopology X := ⟨rfl⟩
      simpa [bSubSOne_def] using
        (thm_discrete_pointwise_implies_quasiNormal_iff_lt (X := X) I I).mp
          fun f _ hf ↦ h f hf)

/-- **Corollary 4.7(3)** (`cor:quasinormal-versus-sigma-uniform:non`):
for any free ideal $\mathcal{I}$ on $\mathbb{N}$,
$\mathrm{non}(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u}) =
\mathrm{add}_\omega(\mathcal{I})$. -/
theorem cor_nonConv_quasiNormal_sigmaUniform_eq_addOmegaOne (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    nonConv (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) = addOmegaOne I :=
  nonConv_eq_of_discrete_iff_lt
    (fun hf ↦ hf.tendstoIdealQuasiNormal)
    (fun hlt _ hf ↦
      thm_quasiNormal_implies_sigmaUniform_of_card_lt' (by simpa [addOmegaOne_def] using hlt) hf)
    (fun X h ↦ by
      let _ : TopologicalSpace X := ⊥
      have _ : DiscreteTopology X := ⟨rfl⟩
      simpa [addOmegaOne_def] using
        (thm_discrete_quasiNormal_implies_sigmaUniform_iff_lt (X := X) I I).mp
          fun f _ hf ↦ h f hf)

end Corollary47

end Papers.arxiv_2308_09557
