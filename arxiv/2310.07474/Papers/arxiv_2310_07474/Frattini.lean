module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Fitting
public import PaperLib.Algebra.SkewBrace.Cocycle
public import Mathlib.Data.ZMod.Basic

/-!
# The Frattini Ideal, Gaschütz's Theorem, and Non-Generators

Formalization of the Frattini-ideal portion of Section 5 (`\label{sec:bnilp}`, lines 957–1025) of
arXiv:2310.07474: definition of the Frattini subbrace/ideal $\mathrm{Frat}(B)$ as the
intersection of $\mathrm{Fit}(B)$ with all maximal left ideals, Lemma `\ref{lemmax}` showing that
$L \cap \mathrm{Fit}(B)$ is an ideal for every maximal left ideal $L$ of a finite skew left brace
$B$, its corollary that $\mathrm{Frat}(B)$ is an ideal, Gaschütz's theorem (Theorem
`\ref{gaschutz}`) showing that $\mathrm{Fit}(B)$ is the join of all abelian minimal ideals when
$\mathrm{Frat}(B) = 0$, the non-generator characterization of $\mathrm{Frat}(B)$ in finite
centrally nilpotent skew left braces, and the order-$6$ skew left brace example (line 1020)
showing the failure of the group-theoretic Frattini quotient properties.

## Main declarations

- **Frattini subbrace and ideal**: `Papers.arxiv_2310_07474.frattiniSubbrace`,
  `Papers.arxiv_2310_07474.isIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal`,
  `Papers.arxiv_2310_07474.isIdeal_frattiniSubbrace`,
  `Papers.arxiv_2310_07474.frattiniIdeal`.
- **Gaschütz's theorem (Theorem `\ref{gaschutz}`)**:
  `Papers.arxiv_2310_07474.isIdeal_inf_of_isAbelian_of_add_eq_univ`,
  `Papers.arxiv_2310_07474.fittingIdeal_eq_sSup_minimal_abelian_of_frattiniIdeal_eq_bot`.
- **Non-generators (L1008–1017)**: `Papers.arxiv_2310_07474.IsNonGenerator`,
  `Papers.arxiv_2310_07474.mem_frattiniIdeal_iff_isNonGenerator`.
- **Order-$6$ counterexample remark (L1020)**: `Papers.arxiv_2310_07474.FrattiniOrder6Add`,
  `Papers.arxiv_2310_07474.frattiniOrder6Action`,
  `Papers.arxiv_2310_07474.frattiniOrder6Equiv`,
  `Papers.arxiv_2310_07474.frattiniOrder6Cocycle`,
  `Papers.arxiv_2310_07474.FrattiniOrder6Brace`,
  `Papers.arxiv_2310_07474.frattiniOrder6Mid`,
  `Papers.arxiv_2310_07474.frattiniOrder6_unique_nonempty_proper_leftIdeal`,
  `Papers.arxiv_2310_07474.fittingIdeal_frattiniOrder6_eq_mid`,
  `Papers.arxiv_2310_07474.frattiniIdeal_frattiniOrder6_eq_mid`,
  `Papers.arxiv_2310_07474.not_isCentrallyNilpotent_frattiniOrder6Brace`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_frattiniOrder6_quotient`,
  `Papers.arxiv_2310_07474.frattiniOrder6_non_group_analogues`.

## Source correspondence

- `main.tex` (arXiv:2310.07474, L957–1025):
  - Definition (L959–961): `frattiniSubbrace`, `frattiniIdeal`.
  - Lemma `\label{lemmax}` (L969–978): `isIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal`.
  - Corollary (L980–982): `isIdeal_frattiniSubbrace`.
  - Theorem `\label{gaschutz}` (L987–1002): `isIdeal_inf_of_isAbelian_of_add_eq_univ`,
    `fittingIdeal_eq_sSup_minimal_abelian_of_frattiniIdeal_eq_bot`.
  - Definition (L1008–1010) & Theorem (L1012–1017): `IsNonGenerator`,
    `mem_frattiniIdeal_iff_isNonGenerator`.
  - Remark (L1020): `FrattiniOrder6Brace`, `frattiniOrder6Mid`,
    `frattiniOrder6_unique_nonempty_proper_leftIdeal`, `fittingIdeal_frattiniOrder6_eq_mid`,
    `frattiniIdeal_frattiniOrder6_eq_mid`, `not_isCentrallyNilpotent_frattiniOrder6Brace`,
    `isCentrallyNilpotent_frattiniOrder6_quotient`, `frattiniOrder6_non_group_analogues`.

## Formalization notes

- Definition (L960): writes "Frattini ideal of $F$" where "of $B$" is meant (`frattiniSubbrace A`
  is defined for a brace $A$, matching the formula $\mathrm{Frat}(B)$ on the same line).
-/

public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Definition, Lemma `\ref{lemmax}`, and Ideality of $\mathrm{Frat}(A)$ -/

section FrattiniIdeal

variable {A : Type*} [SkewLeftBrace A]

private instance instFiniteSubbrace [Finite A] : Finite (Subbrace A) :=
  Finite.of_injective (fun S : Subbrace A ↦ (S : Set A)) SetLike.coe_injective

private instance instFiniteIdeal [Finite A] : Finite (Ideal A) :=
  Finite.of_injective (fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

variable (A) in
/-- **Definition (L959–961)**: the **Frattini subbrace** $\mathrm{Frat}(A)$ is the intersection of
$\mathrm{Fit}(A)$ with all maximal left ideals of $A$. -/
noncomputable def frattiniSubbrace : Subbrace A :=
  sInf {L : Subbrace A | IsMaximalLeftIdeal L} ⊓ (fittingIdeal A).toSubbrace

variable (A) in
theorem frattiniSubbrace_def :
    frattiniSubbrace A =
      sInf {L : Subbrace A | IsMaximalLeftIdeal L} ⊓ (fittingIdeal A).toSubbrace := by
  rfl

/-- Membership characterization for `frattiniSubbrace A`. -/
@[simp, grind =]
theorem mem_frattiniSubbrace_iff {a : A} :
    a ∈ frattiniSubbrace A ↔
      (∀ L : Subbrace A, IsMaximalLeftIdeal L → a ∈ L) ∧ a ∈ fittingIdeal A := by
  simp only [frattiniSubbrace_def, Subbrace.mem_inf, Subbrace.mem_sInf, Ideal.mem_toSubbrace]
  rfl

private lemma strongLeftIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal [Finite A]
    {L : Subbrace A} (hL : IsMaximalLeftIdeal L) (hFL : ¬ (fittingIdeal A).toSubbrace ≤ L) :
    (L ⊓ (fittingIdeal A).toSubbrace).IsStrongLeftIdeal := by
  obtain ⟨hL_left, _, hL_max⟩ := isMaximalLeftIdeal_iff.mp hL
  let F : Ideal A := fittingIdeal A
  let K : Subbrace A := L ⊓ F.toSubbrace
  have hK_left : K.IsLeftIdeal := fun a x hx ↦ ⟨hL_left a x hx.1, F.lambdaFun_mem a hx.2⟩
  let normK : Subgroup (Multiplicative A) :=
    Subgroup.normalizer (K.toAddSubgroup.toSubgroup : Set (Multiplicative A))
  let normAdd : AddSubgroup A := normK.toAddSubgroup'
  have hmem_normAdd : ∀ g : A, g ∈ normAdd ↔ ∀ x : A, x ∈ K ↔ g + x + -g ∈ K := fun g ↦ by
    change Multiplicative.ofAdd g ∈ normK ↔ _
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h x
      have hx := h (Multiplicative.ofAdd x)
      change x ∈ K ↔ (Multiplicative.ofAdd g * Multiplicative.ofAdd x *
        (Multiplicative.ofAdd g)⁻¹).toAdd ∈ K at hx
      simpa only [toAdd_mul, toAdd_inv, toAdd_ofAdd, add_assoc] using hx
    · intro h x
      have hx := h x.toAdd
      change x.toAdd ∈ K ↔
        (Multiplicative.ofAdd g * x * (Multiplicative.ofAdd g)⁻¹).toAdd ∈ K
      simpa only [toAdd_mul, toAdd_inv, toAdd_ofAdd, add_assoc] using hx
  have hnormAdd_lam : ∀ a : A, ∀ g ∈ normAdd, lambdaFun a g ∈ normAdd := fun a g hg ↦ by
    rw [hmem_normAdd] at hg ⊢
    intro x
    constructor
    · intro hxK
      have h3 := hK_left a _ ((hg (lambdaFun a⁻¹ x)).mp (hK_left a⁻¹ x hxK))
      rwa [lambdaFun_add, lambdaFun_add, lambdaFun_neg, lambdaFun_self_inv] at h3
    · intro hconj
      have h1 := hK_left a⁻¹ _ hconj
      rw [lambdaFun_add, lambdaFun_add, lambdaFun_neg, lambdaFun_inv_self] at h1
      have h2 := hK_left a _ ((hg (lambdaFun a⁻¹ x)).mpr h1)
      rwa [lambdaFun_self_inv] at h2
  let N : Subbrace A := Subbrace.ofLambdaInvariant normAdd hnormAdd_lam
  have hLN : L ≤ N := by
    intro g hg
    change g ∈ normAdd
    rw [hmem_normAdd]
    intro x
    have hFnorm := F.instNormalToAddSubgroup
    refine ⟨fun hx ↦ ⟨L.add_mem' (L.add_mem' hg hx.1) (L.neg_mem' hg), hFnorm.conj_mem x hx.2 g⟩,
      fun hx ↦ ⟨?_, ?_⟩⟩
    · have h := L.add_mem' (L.add_mem' (L.neg_mem' hg) hx.1) hg
      have heq : -g + (g + x + -g) + g = x := by simp [add_assoc]
      exact heq ▸ h
    · have h := hFnorm.conj_mem _ hx.2 (-g)
      have heq : -g + (g + x + -g) + -(-g) = x := by simp [add_assoc]
      exact heq ▸ h
  have hK_lt_F : K < F.toSubbrace := lt_of_le_of_ne inf_le_right fun heq ↦
    hFL (heq ▸ inf_le_left)
  have hFnil : Group.IsNilpotent (Multiplicative F) := by
    have : IsCentrallyNilpotent F :=
      isBCentrallyNilpotent_fittingIdeal_of_finite.isCentrallyNilpotent
    exact IsCentrallyNilpotent.isNilpotent_addGroup
  have hnorm_cond :=
    @Group.normalizerCondition_of_isNilpotent (Multiplicative F) _ hFnil
  let KF : Subgroup (Multiplicative F) :=
    { carrier := {x : Multiplicative F | x.toAdd.1 ∈ K}
      one_mem' := K.zero_mem'
      mul_mem' := fun hx hy ↦ K.add_mem' hx hy
      inv_mem' := fun hx ↦ K.neg_mem' hx }
  have hKF_lt : KF < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hK_lt_F.ne
    exact le_antisymm inf_le_right fun a ha ↦
      show (Multiplicative.ofAdd (⟨a, ha⟩ : F) : Multiplicative F) ∈ KF from
        htop ▸ Subgroup.mem_top _
  obtain ⟨f, hf_norm, hf_nmem⟩ := IsConcreteLE.exists_of_lt (hnorm_cond KF hKF_lt)
  have hf_in_N : f.toAdd.1 ∈ N := by
    rw [show f.toAdd.1 ∈ N ↔ f.toAdd.1 ∈ normAdd from Iff.rfl, hmem_normAdd]
    intro x
    by_cases hxF : x ∈ F
    · have hnorm_f :=
        Subgroup.mem_normalizer_iff.mp hf_norm (Multiplicative.ofAdd (⟨x, hxF⟩ : F))
      have heq : f.toAdd.1 + x + -f.toAdd.1 =
          ((f * Multiplicative.ofAdd (⟨x, hxF⟩ : F) * f⁻¹).toAdd).1 := rfl
      rw [heq]
      exact hnorm_f
    · have hxnK : x ∉ K := fun hxK ↦ hxF hxK.2
      have hconjnK : f.toAdd.1 + x + -f.toAdd.1 ∉ K := fun hc ↦ by
        have h1 := (F.instNormalToAddSubgroup).conj_mem _ hc.2 (-f.toAdd.1)
        have hEq : -f.toAdd.1 + (f.toAdd.1 + x + -f.toAdd.1) + -(-f.toAdd.1) = x := by
          simp [add_assoc]
        exact hxF (hEq ▸ h1)
      exact iff_of_false hxnK hconjnK
  have hf_nmem_L : f.toAdd.1 ∉ L := fun hfL ↦ hf_nmem ⟨hfL, f.toAdd.2⟩
  have hN_top : N = ⊤ := hL_max N (Subbrace.isLeftIdeal_ofLambdaInvariant normAdd hnormAdd_lam)
    (lt_of_le_of_ne hLN fun hEq ↦ hf_nmem_L (hEq ▸ hf_in_N))
  have hnormK_top : normK = ⊤ := AddSubgroup.toSubgroup.symm.injective <| by
    change normAdd = ⊤
    exact SetLike.ext fun g ↦
      show g ∈ N ↔ g ∈ (⊤ : AddSubgroup A) by rw [hN_top]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  have hK_norm : K.toAddSubgroup.Normal := by
    have hsub := Subgroup.normalizer_eq_top_iff.mp hnormK_top
    exact ⟨fun n hn g ↦ by
      have hm := hsub.conj_mem (Multiplicative.ofAdd n) hn (Multiplicative.ofAdd g)
      change (Multiplicative.ofAdd g * Multiplicative.ofAdd n *
        (Multiplicative.ofAdd g)⁻¹).toAdd ∈ K.toAddSubgroup at hm
      simpa only [toAdd_mul, toAdd_inv, toAdd_ofAdd, add_assoc] using hm⟩
  exact ⟨hK_left, hK_norm⟩

/-- **Lemma `\ref{lemmax}`**: in a finite skew left brace $A$, for every maximal left ideal $L$,
the intersection $L \cap \mathrm{Fit}(A)$ is an ideal of $A$. -/
theorem isIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal [Finite A] {L : Subbrace A}
    (hL : IsMaximalLeftIdeal L) : (L ⊓ (fittingIdeal A).toSubbrace).IsIdeal := by
  classical
  obtain ⟨hL_left, _, hL_max⟩ := isMaximalLeftIdeal_iff.mp hL
  let F : Ideal A := fittingIdeal A
  by_cases hFL : F.toSubbrace ≤ L
  · rw [inf_eq_right.mpr hFL]; exact F.isIdeal_toSubbrace
  · have hKF_strong : (L ⊓ F.toSubbrace).IsStrongLeftIdeal :=
      strongLeftIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal hL hFL
    let K : Subbrace A := L ⊓ F.toSubbrace
    have hFnil : IsBCentrallyNilpotent F := isBCentrallyNilpotent_fittingIdeal_of_finite
    obtain ⟨n, J, hJ0, hJn, hJmono, hJstep⟩ :=
      isBCentrallyNilpotent_iff_exists_idealChain.mp hFnil
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ ¬ (J i).toSubbrace ≤ K
    have hn_mem : Fin.last n ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hle ↦ hFL ((hJn ▸ hle).trans inf_le_left)⟩
    obtain ⟨m, hm_mem, hm_min⟩ := S.exists_min_image Fin.val ⟨Fin.last n, hn_mem⟩
    have hm_nmem : ¬ (J m).toSubbrace ≤ K := (Finset.mem_filter.mp hm_mem).2
    have hm_ne0 : m ≠ 0 := fun h0 ↦ hm_nmem (by rw [h0, hJ0, Ideal.toSubbrace_bot]; exact bot_le)
    obtain ⟨i, hi_eq⟩ : ∃ i : Fin n, m = i.succ := by
      have hmpos : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ hm_ne0 (Fin.ext h0)
      refine ⟨⟨m.1 - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hi_le : (J i.castSucc).toSubbrace ≤ K := by
      by_contra hnot
      have hmem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := hm_min i.castSucc hmem
      rw [hi_eq, Fin.val_succ, Fin.val_castSucc] at hle
      omega
    have hi_nle : ¬ (J i.succ).toSubbrace ≤ K := hi_eq ▸ hm_nmem
    let T : Subbrace A := supStrongLeftIdeal hKF_strong.isLeftIdeal (J i.succ).isIdeal_toSubbrace.1
    have hT_left : T.IsLeftIdeal := isLeftIdeal_supStrongLeftIdeal _ _
    have hT_norm : T.toAddSubgroup.Normal := by
      have : K.toAddSubgroup.Normal := hKF_strong.addNormal
      have heq : T.toAddSubgroup = K.toAddSubgroup ⊔ (J i.succ).toAddSubgroup :=
        supStrongLeftIdeal_def _ _
      rw [heq]
      exact AddSubgroup.sup_normal K.toAddSubgroup (J i.succ).toAddSubgroup
    have hT_strong : T.IsStrongLeftIdeal := ⟨hT_left, hT_norm⟩
    have hT_nle_L : ¬ T ≤ L := fun hTL ↦ hi_nle fun x hx ↦
      ⟨hTL (show x ∈ T from (mem_supStrongLeftIdeal_iff _ _).mpr
        (AddSubgroup.mem_sup_right (T := (J i.succ).toAddSubgroup) hx)),
        (hJn ▸ hJmono (Fin.le_last i.succ)) hx⟩
    have hTL_top : supStrongLeftIdeal hL_left hT_strong = ⊤ := by
      refine hL_max _ (isLeftIdeal_supStrongLeftIdeal _ _) ?_
      rw [supStrongLeftIdeal_eq_sup]
      exact lt_of_le_of_ne le_sup_left fun heq ↦ hT_nle_L (heq ▸ le_sup_right)
    have hK_ideal_T : ∀ x ∈ K, ∀ t ∈ T, star x t ∈ K := by
      intro x hxK t htT
      have : K.toAddSubgroup.Normal := hKF_strong.addNormal
      obtain ⟨y, hyK, j, hj, rfl⟩ :=
        (AddSubgroup.mem_sup_of_normal_right (s := K.toAddSubgroup)
          (t := (J i.succ).toAddSubgroup)).mp ((mem_supStrongLeftIdeal_iff _ _).mp htT)
      rw [star_add x y j, sub_eq_add_neg]
      have hxy : star x y ∈ K := K.star_mem hxK hyK
      have hxj : star x j ∈ K := hi_le <| (hJstep i) <| by
        rw [idealCommutator_symm]; exact star_mem_idealCommutator_left hxK.2 hj
      have hconj : y + star x j + -y ∈ K := hKF_strong.addNormal.conj_mem _ hxj y
      exact (by simp only [add_assoc] : star x y + y + star x j + -y =
        star x y + (y + star x j + -y)) ▸ K.add_mem' hxy hconj
    rw [Subbrace.isIdeal_iff_star_mem]
    refine ⟨hKF_strong, fun x hxK a ↦ ?_⟩
    have ha_mem : a ∈ (T : Set A) + (L : Set A) := by
      have h1 : a ∈ supStrongLeftIdeal hL_left hT_strong := hTL_top ▸ Subbrace.mem_top a
      have hsup_comm : ((L : Set A) + (T : Set A)) = (T : Set A) + (L : Set A) := by
        ext z; simp only [Set.mem_add, SetLike.mem_coe]
        exact ⟨fun ⟨l, hl, t, ht, h⟩ ↦ ⟨l + t + -l, hT_norm.conj_mem t ht l, l, hl,
            by rw [← h]; simp [add_assoc]⟩,
          fun ⟨t, ht, l, hl, h⟩ ↦ ⟨l, hl, -l + t + l, by
            simpa using hT_norm.conj_mem t ht (-l), by rw [← h]; simp [add_assoc]⟩⟩
      rwa [← hsup_comm, ← coe_supStrongLeftIdeal_add hL_left hT_strong]
    obtain ⟨t, htT, l, hlL, rfl⟩ := Set.mem_add.mp ha_mem
    rw [star_add x t l, sub_eq_add_neg]
    have hxt : star x t ∈ K := hK_ideal_T x hxK t htT
    have hxl : star x l ∈ K := ⟨L.star_mem hxK.1 hlL, F.star_mem_right hxK.2 l⟩
    have hconj : t + star x l + -t ∈ K := hKF_strong.addNormal.conj_mem _ hxl t
    exact (by simp only [add_assoc] : star x t + t + star x l + -t =
      star x t + (t + star x l + -t)) ▸ K.add_mem' hxt hconj

/-- **Corollary (L980–982)**: in a finite skew left brace $A$, $\mathrm{Frat}(A)$ is an ideal
of $A$. -/
theorem isIdeal_frattiniSubbrace [Finite A] : (frattiniSubbrace A).IsIdeal := by
  by_cases hne : ∃ L : Subbrace A, IsMaximalLeftIdeal L
  · have hEq : frattiniSubbrace A =
        sInf {K : Subbrace A | ∃ L : Subbrace A, IsMaximalLeftIdeal L ∧
          K = L ⊓ (fittingIdeal A).toSubbrace} := by
      apply le_antisymm
      · intro a ha
        rw [Subbrace.mem_sInf]
        rintro K ⟨L, hL, rfl⟩
        exact ⟨(mem_frattiniSubbrace_iff.mp ha).1 L hL, (mem_frattiniSubbrace_iff.mp ha).2⟩
      · intro a ha
        rw [Subbrace.mem_sInf] at ha
        rw [mem_frattiniSubbrace_iff]
        refine ⟨fun L hL ↦ (ha _ ⟨L, hL, rfl⟩).1, ?_⟩
        obtain ⟨L₀, hL₀⟩ := hne
        exact (ha _ ⟨L₀, hL₀, rfl⟩).2
    rw [hEq, Subbrace.isIdeal_iff_starSubgroup_both]
    have hid : ∀ K ∈ {K : Subbrace A | ∃ L : Subbrace A, IsMaximalLeftIdeal L ∧
          K = L ⊓ (fittingIdeal A).toSubbrace}, K.IsIdeal := by
      rintro _ ⟨L, hL, rfl⟩; exact isIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal hL
    refine ⟨⟨fun n hn g ↦ Subbrace.mem_sInf.mpr fun K hK ↦
        (hid K hK).1.addNormal.conj_mem n (Subbrace.mem_sInf.mp hn K hK) g⟩,
      starSubgroup_le_iff.mpr fun a _ x hx ↦ Subbrace.mem_sInf.mpr fun K hK ↦ by
        rw [star_eq_lambdaFun_sub]
        exact sub_mem ((hid K hK).1.isLeftIdeal a x (Subbrace.mem_sInf.mp hx K hK))
          (Subbrace.mem_sInf.mp hx K hK),
      starSubgroup_le_iff.mpr fun x hx a _ ↦ Subbrace.mem_sInf.mpr fun K hK ↦
        ((Subbrace.isIdeal_iff_star_mem K).mp (hid K hK)).2 x (Subbrace.mem_sInf.mp hx K hK) a⟩
  · have htriv : (⊥ : Subbrace A) = ⊤ := by
      by_contra hne_top
      have hbot_left : (⊥ : Subbrace A).IsLeftIdeal := fun _ _ hx ↦ by
        rw [Subbrace.mem_bot.mp hx, lambdaFun_zero_right]; rfl
      obtain ⟨M, _, hMmax⟩ := Finite.exists_le_maximal (a := (⊥ : Subbrace A))
        (p := fun T : Subbrace A ↦ T.IsLeftIdeal ∧ T ≠ ⊤) ⟨hbot_left, hne_top⟩
      refine hne ⟨M, isMaximalLeftIdeal_iff.mpr ⟨hMmax.1.1, hMmax.1.2, fun T hT hMT ↦ ?_⟩⟩
      by_contra hTne
      exact hMT.not_ge (hMmax.2 ⟨hT, hTne⟩ hMT.le)
    have hF_top : frattiniSubbrace A = (⊤ : Ideal A).toSubbrace := by
      apply le_antisymm le_top
      intro x _
      rw [mem_frattiniSubbrace_iff]
      refine ⟨fun L hL ↦ (hne ⟨L, hL⟩).elim, ?_⟩
      have h0 : x = 0 := by rw [← Subbrace.mem_bot, htriv]; exact Subbrace.mem_top x
      exact h0 ▸ zero_mem _
    rw [hF_top]
    exact (⊤ : Ideal A).isIdeal_toSubbrace

variable (A) in
/-- **The Frattini ideal** $\mathrm{Frat}(A) \trianglelefteq A$ of a finite skew left brace $A$. -/
noncomputable def frattiniIdeal [Finite A] : Ideal A :=
  Ideal.ofSubbrace (frattiniSubbrace A) isIdeal_frattiniSubbrace

@[simp, grind =]
theorem toSubbrace_frattiniIdeal [Finite A] :
    (frattiniIdeal A).toSubbrace = frattiniSubbrace A := by rfl

@[simp, grind =]
theorem mem_frattiniIdeal_iff [Finite A] {a : A} :
    a ∈ frattiniIdeal A ↔
      (∀ L : Subbrace A, IsMaximalLeftIdeal L → a ∈ L) ∧ a ∈ fittingIdeal A :=
  mem_frattiniSubbrace_iff

end FrattiniIdeal

/-! ### 2. Gaschütz's Theorem (Theorem `\ref{gaschutz}`) and Non-Generators -/

section Gaschutz

variable {A : Type*} [SkewLeftBrace A]

private instance instFiniteSubbrace' [Finite A] : Finite (Subbrace A) :=
  Finite.of_injective (fun S : Subbrace A ↦ (S : Set A)) SetLike.coe_injective

private instance instFiniteIdeal' [Finite A] : Finite (Ideal A) :=
  Finite.of_injective (fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

/-- Auxiliary lemma (`[BallesterEstebanJimenezPerezC-solublebraces, Lemma 27]`): if $N$ is an
abelian ideal of $A$ and $S \le A$ is a subbrace such that $S + N = A$, then $S \cap N$ is an
ideal of $A$. -/
theorem isIdeal_inf_of_isAbelian_of_add_eq_univ {N : Ideal A} (hN : IsAbelian N)
    {S : Subbrace A} (hSN : (S : Set A) + (N : Set A) = Set.univ) :
    (S ⊓ N.toSubbrace).IsIdeal := by
  have hN_cent : ∀ x ∈ N, ∀ y ∈ N,
      star x y = 0 ∧ x + y = y + x := fun x hx y hy ↦ by
    have hmem : (⟨x, hx⟩ : N) ∈ center N := (isAbelian_iff (A := N)).mp hN ▸ Ideal.mem_top _
    have hs := (mem_center_iff_star_eq_zero.mp hmem).1 ⟨y, hy⟩
    have hc := (mem_center_iff.mp hmem).2.1 ⟨y, hy⟩
    exact ⟨congrArg Subtype.val hs, congrArg Subtype.val hc⟩
  have hsplit : ∀ a : A, ∃ s ∈ S, ∃ n ∈ N, s + n = a := fun a ↦
    Set.mem_add.mp (hSN.symm ▸ Set.mem_univ a)
  rw [Subbrace.isIdeal_iff_star_mem]
  refine ⟨⟨fun a x hx ↦ ?_, ⟨fun x hx a ↦ ?_⟩⟩, fun x hx a ↦ ?_⟩
  · obtain ⟨s, hsS, n, hnN, rfl⟩ := hsplit a
    have hlam : lambdaFun (s + n) x = lambdaFun s x := by
      have hmul : s + n = s * lambdaFun s⁻¹ n := add_eq_mul_lambdaFun_inv s n
      have hln : lambdaFun s⁻¹ n ∈ N := N.lambdaFun_mem s⁻¹ hnN
      have hlam_n : lambdaFun (lambdaFun s⁻¹ n) x = x := by
        rw [lambdaFun_eq_star_add, (hN_cent _ hln x hx.2).1, zero_add]
      rw [hmul, lambdaFun_mul, hlam_n]
    have hN_lam : lambdaFun (s + n) x ∈ N := N.lambdaFun_mem (s + n) hx.2
    have hS_lam : lambdaFun s x ∈ S := S.lambdaFun_mem hsS hx.1
    exact ⟨hlam ▸ hS_lam, hN_lam⟩
  · obtain ⟨s, hsS, n, hnN, rfl⟩ := hsplit a
    have hadd_n : n + x + -n = x := by
      rw [(hN_cent n hnN x hx.2).2, add_assoc, add_neg_cancel, add_zero]
    have hS_conj : s + x + -s ∈ S := S.add_mem' (S.add_mem' hsS hx.1) (S.neg_mem' hsS)
    have hN_conj : (s + n) + x + -(s + n) ∈ N := N.add_conj_mem hx.2 (s + n)
    have hEq : (s + n) + x + -(s + n) = s + x + -s := by
      calc (s + n) + x + -(s + n)
          = s + (n + x + -n) + -s := by simp [neg_add_rev, add_assoc]
        _ = s + x + -s := by rw [hadd_n]
    exact ⟨hEq ▸ hS_conj, hN_conj⟩
  · obtain ⟨s, hsS, n, hnN, rfl⟩ := hsplit a
    rw [star_add x s n, sub_eq_add_neg]
    have hxn0 : star x n = 0 := (hN_cent x hx.2 n hnN).1
    have hxsS : star x s ∈ S := S.star_mem hx.1 hsS
    have hxsN : star x s ∈ N := N.star_mem_right hx.2 s
    rw [hxn0, add_zero, add_neg_cancel_right]
    exact ⟨hxsS, hxsN⟩

private lemma isAbelian_of_le_isAbelian {I J : Ideal A} (hIJ : I ≤ J) (hJ : IsAbelian J) :
    IsAbelian I := by
  rw [isAbelian_iff]
  ext ⟨x, hx⟩
  simp only [Ideal.mem_top, iff_true, mem_center_iff_star_eq_zero]
  have hmem : (⟨x, hIJ hx⟩ : J) ∈ center J := (isAbelian_iff (A := J)).mp hJ ▸ Ideal.mem_top _
  have hc := mem_center_iff_star_eq_zero.mp hmem
  refine ⟨fun ⟨y, hy⟩ ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  · change star x y = 0; exact congrArg Subtype.val (hc.1 ⟨y, hIJ hy⟩)
  · change star y x = 0; exact congrArg Subtype.val (hc.2.1 ⟨y, hIJ hy⟩)
  · change x + y - x - y = 0; exact congrArg Subtype.val (hc.2.2 ⟨y, hIJ hy⟩)

private lemma derived_eq_bot_of_frattiniIdeal_eq_bot [Finite A]
    (hFrat : frattiniIdeal A = ⊥) :
    IsAbelian (fittingIdeal A) := by
  let F : Ideal A := fittingIdeal A
  let D : Ideal A := idealCommutator F F
  have hDF : D ≤ F := idealCommutator_le_left F F
  have hD_le_Frat : D ≤ frattiniIdeal A := by
    change D.toSubbrace ≤ (frattiniIdeal A).toSubbrace
    intro x hx
    rw [toSubbrace_frattiniIdeal, mem_frattiniSubbrace_iff]
    refine ⟨fun L hL ↦ ?_, hDF hx⟩
    by_contra hxL
    obtain ⟨hL_left, _, hL_max⟩ := isMaximalLeftIdeal_iff.mp hL
    have hD_strong : D.toSubbrace.IsStrongLeftIdeal := D.isIdeal_toSubbrace.1
    have hDL_top : supStrongLeftIdeal hL_left hD_strong = ⊤ := by
      refine hL_max _ (isLeftIdeal_supStrongLeftIdeal _ _) ?_
      rw [supStrongLeftIdeal_eq_sup]
      exact lt_of_le_of_ne le_sup_left fun heq ↦ hxL ((heq ▸ le_sup_right : D.toSubbrace ≤ L) hx)
    have hK_ideal : (L ⊓ F.toSubbrace).IsIdeal :=
      isIdeal_inf_fittingIdeal_of_isMaximalLeftIdeal hL
    let K : Ideal A := Ideal.ofSubbrace (L ⊓ F.toSubbrace) hK_ideal
    have hKF : K ≤ F := fun _ h ↦ h.2
    have hF_eq : F = K ⊔ D := by
      refine le_antisymm ?_ (sup_le hKF hDF)
      intro y hyF
      have hy_mem : y ∈ (L : Set A) + (D : Set A) := by
        have h1 : y ∈ ((supStrongLeftIdeal hL_left hD_strong : Subbrace A) : Set A) :=
          hDL_top ▸ Subbrace.mem_top y
        rwa [coe_supStrongLeftIdeal_add hL_left hD_strong] at h1
      obtain ⟨l, hlL, d, hdD, rfl⟩ := Set.mem_add.mp hy_mem
      have hlF : l ∈ F := by
        have := F.toAddSubgroup.sub_mem hyF (hDF hdD)
        simpa [add_sub_cancel_right] using this
      change l + d ∈ (K.toAddSubgroup ⊔ D.toAddSubgroup : AddSubgroup A)
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ⟨hlL, hlF⟩)
        (AddSubgroup.mem_sup_right hdD)
    have hF_nil : IsBCentrallyNilpotent F := isBCentrallyNilpotent_fittingIdeal_of_finite
    have hF_mod := hF_nil.map_quotient K
    have hmap_ne_bot : F.map (Ideal.Quotient.mk_surjective K) ≠ ⊥ := fun hbot ↦ by
      have hFK : F ≤ K := fun y hyF ↦ by
        have hq : Ideal.Quotient.mk K y ∈ F.map (Ideal.Quotient.mk_surjective K) := ⟨y, hyF, rfl⟩
        rw [hbot, Ideal.mem_bot] at hq
        exact (Ideal.Quotient.mk_eq_zero_iff K).mp hq
      exact hxL (hFK (hDF hx)).1
    have hcomm_lt : idealCommutator (F.map (Ideal.Quotient.mk_surjective K))
        (F.map (Ideal.Quotient.mk_surjective K)) <
        F.map (Ideal.Quotient.mk_surjective K) := by
      have h1 : idealCommutator (F.map (Ideal.Quotient.mk_surjective K))
          (F.map (Ideal.Quotient.mk_surjective K)) =
          lowerBCentralSeries (F.map (Ideal.Quotient.mk_surjective K)) 1 := by
        rw [lowerBCentralSeries_succ, lowerBCentralSeries_zero]
      have hne : lowerBCentralSeries (F.map (Ideal.Quotient.mk_surjective K)) 1 ≠
          F.map (Ideal.Quotient.mk_surjective K) := by
        intro heq
        have hall : ∀ n : ℕ, lowerBCentralSeries (F.map (Ideal.Quotient.mk_surjective K)) n =
            F.map (Ideal.Quotient.mk_surjective K) := fun n ↦ by
          induction n with
          | zero => rw [lowerBCentralSeries_zero]
          | succ n ih => rw [lowerBCentralSeries_succ, ih]; exact h1.trans heq
        obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hF_mod.1
        exact hmap_ne_bot (hall n ▸ hn)
      rw [h1]
      exact lt_of_le_of_ne (lowerBCentralSeries_le _ 1) hne
    have hD_map : D.map (Ideal.Quotient.mk_surjective K) =
        F.map (Ideal.Quotient.mk_surjective K) := by
      apply le_antisymm (fun _ ⟨y, hy, hEq⟩ ↦ ⟨y, hDF hy, hEq⟩)
      rintro _ ⟨y, hyF, rfl⟩
      have hyKD : y ∈ (K : Set A) + (D : Set A) := by
        rw [← Ideal.coe_sup_add, ← hF_eq]; exact hyF
      obtain ⟨k, hkK, d, hdD, rfl⟩ := Set.mem_add.mp hyKD
      refine ⟨d, hdD, ?_⟩
      rw [map_add, (Ideal.Quotient.mk_eq_zero_iff K).mpr hkK, zero_add]
    rw [← map_idealCommutator (Ideal.Quotient.mk_surjective K), hD_map] at hcomm_lt
    exact hcomm_lt.ne rfl
  have hD_bot : D = ⊥ := le_bot_iff.mp (hFrat ▸ hD_le_Frat)
  rw [isAbelian_iff]
  ext ⟨x, hx⟩
  simp only [Ideal.mem_top, iff_true, mem_center_iff_star_eq_zero]
  refine ⟨fun ⟨y, hy⟩ ↦ Subtype.ext (Ideal.mem_bot.mp (hD_bot ▸
      star_mem_idealCommutator_left hx hy)),
    fun ⟨y, hy⟩ ↦ Subtype.ext (Ideal.mem_bot.mp (hD_bot ▸
      star_mem_idealCommutator_right hx hy)),
    fun ⟨y, hy⟩ ↦ Subtype.ext (Ideal.mem_bot.mp (hD_bot ▸
      addComm_mem_idealCommutator hx hy))⟩

/-- **Theorem `\ref{gaschutz}` (Gaschütz's theorem for finite skew left braces)**:
in a finite skew left brace $A$ with $\mathrm{Frat}(A) = 0$, $\mathrm{Fit}(A)$ is the join
(product/sum) of all abelian minimal ideals of $A$. -/
theorem fittingIdeal_eq_sSup_minimal_abelian_of_frattiniIdeal_eq_bot [Finite A]
    (hFrat : frattiniIdeal A = ⊥) :
    fittingIdeal A = sSup {M : Ideal A | Ideal.IsMinimal M ∧ IsAbelian M} := by
  classical
  let F : Ideal A := fittingIdeal A
  let N : Ideal A := sSup {M : Ideal A | Ideal.IsMinimal M ∧ IsAbelian M}
  have hF_ab : IsAbelian F := derived_eq_bot_of_frattiniIdeal_eq_bot hFrat
  have hNF : N ≤ F :=
    sSup_le fun M ⟨_, hMab⟩ ↦ le_fittingIdeal (isBCentrallyNilpotent_of_isAbelian hMab)
  refine le_antisymm ?_ hNF
  obtain ⟨S, _, hSmin⟩ := Finite.exists_le_minimal (a := (⊤ : Subbrace A))
    (p := fun T : Subbrace A ↦ T.supIdeal N = ⊤) (by
      apply le_antisymm le_top
      intro a _; exact AddSubgroup.mem_sup_left (Subbrace.mem_top a))
  have hSN_eq : S.supIdeal N = ⊤ := hSmin.1
  have hSN_add : (S : Set A) + (N : Set A) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro a
    have ha : a ∈ S.supIdeal N := hSN_eq ▸ Subbrace.mem_top a
    have hnorm := N.instNormalToAddSubgroup
    exact (AddSubgroup.add_normal S.toAddSubgroup N.toAddSubgroup) ▸ ha
  have hN_ab : IsAbelian N := isAbelian_of_le_isAbelian hNF hF_ab
  have hSN_ideal : (S ⊓ N.toSubbrace).IsIdeal :=
    isIdeal_inf_of_isAbelian_of_add_eq_univ hN_ab hSN_add
  have hSN_bot : S ⊓ N.toSubbrace = ⊥ := by
    let SN : Ideal A := Ideal.ofSubbrace (S ⊓ N.toSubbrace) hSN_ideal
    have hSN_le_Frat : SN ≤ frattiniIdeal A := by
      change SN.toSubbrace ≤ (frattiniIdeal A).toSubbrace
      rw [toSubbrace_frattiniIdeal]
      refine le_inf (le_sInf fun L hL ↦ ?_) (fun _ h ↦ hNF h.2)
      by_contra hSN_nle_L
      obtain ⟨hL_left, _, hL_max⟩ := isMaximalLeftIdeal_iff.mp hL
      have hSN_strong : SN.toSubbrace.IsStrongLeftIdeal := SN.isIdeal_toSubbrace.1
      have hSNL_top : supStrongLeftIdeal hL_left hSN_strong = ⊤ := by
        refine hL_max _ (isLeftIdeal_supStrongLeftIdeal _ _) ?_
        rw [supStrongLeftIdeal_eq_sup]
        exact lt_of_le_of_ne le_sup_left fun heq ↦ hSN_nle_L (heq ▸ le_sup_right)
      have hSL_nle : S.toAddSubgroup ⊓ L.toAddSubgroup ⊔ SN.toAddSubgroup =
          S.toAddSubgroup := by
        refine le_antisymm (sup_le inf_le_left (fun _ h ↦ h.1)) fun s hsS ↦ ?_
        have hs_mem : s ∈ (L : Set A) + (SN : Set A) := by
          have h1 : s ∈ ((supStrongLeftIdeal hL_left hSN_strong : Subbrace A) : Set A) :=
            hSNL_top ▸ Subbrace.mem_top s
          rwa [coe_supStrongLeftIdeal_add hL_left hSN_strong] at h1
        obtain ⟨l, hlL, u, huSN, hEq⟩ := Set.mem_add.mp hs_mem
        have hlS : l ∈ S := by
          have := S.toAddSubgroup.sub_mem hsS huSN.1
          simpa [← hEq, add_sub_cancel_right] using this
        exact hEq ▸ AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ⟨hlS, hlL⟩)
          (AddSubgroup.mem_sup_right huSN)
      let K₀ : Subbrace S := L.comap S.subtype
      let J₀ : Ideal S := SN.comap S.subtype
      have hK₀_left : K₀.IsLeftIdeal := fun a x hx ↦ hL_left a.1 x hx
      have hJ₀_nle_K₀ : ¬ J₀.toSubbrace ≤ K₀ := fun hle ↦ hSN_nle_L fun x hx ↦
        hle (x := ⟨x, hx.1⟩) hx
      obtain ⟨M', hK₀_le_M', hM'_max⟩ := Finite.exists_le_maximal (a := K₀)
        (p := fun T : Subbrace S ↦ T.IsLeftIdeal ∧ ¬ J₀.toSubbrace ≤ T) ⟨hK₀_left, hJ₀_nle_K₀⟩
      have hM'_prop' : M'.IsLeftIdeal ∧ ¬ J₀.toSubbrace ≤ M' := hM'_max.1
      have hM'_maxLeft : IsMaximalLeftIdeal M' := by
        refine isMaximalLeftIdeal_iff.mpr ⟨hM'_prop'.1, fun htop ↦ hM'_prop'.2 (htop ▸ le_top),
          fun T' hT' hMT' ↦ ?_⟩
        have hJ₀_le_T' : J₀.toSubbrace ≤ T' := by
          by_contra hnot
          exact hMT'.not_ge (hM'_max.2 ⟨hT', hnot⟩ hMT'.le)
        refine eq_top_iff.mpr fun s _ ↦ ?_
        have hsS : s.1 ∈ S.toAddSubgroup := s.2
        have hs_mem : s.1 ∈ S.toAddSubgroup ⊓ L.toAddSubgroup ⊔ SN.toAddSubgroup :=
          hSL_nle.symm ▸ hsS
        have : SN.toAddSubgroup.Normal := SN.instNormalToAddSubgroup
        obtain ⟨u, hu, v, hv, hEq⟩ :=
          (AddSubgroup.mem_sup_of_normal_right
            (s := S.toAddSubgroup ⊓ L.toAddSubgroup) (t := SN.toAddSubgroup)).mp hs_mem
        have hu' : (⟨u, hu.1⟩ : S) ∈ T' := hMT'.le (hK₀_le_M' hu.2)
        have hv' : (⟨v, hv.1⟩ : S) ∈ T' := hJ₀_le_T' hv
        have hs_eq : s = ⟨u, hu.1⟩ + ⟨v, hv.1⟩ := Subtype.ext hEq.symm
        exact hs_eq ▸ T'.add_mem' hu' hv'
      have hJ₀_le_X : ∀ M : Subbrace S, IsMaximalLeftIdeal M → J₀.toSubbrace ≤ M := by
        intro M hM
        by_contra hnot
        obtain ⟨hM_left, hM_ne, hM_max⟩ := isMaximalLeftIdeal_iff.mp hM
        have hJ₀_strong : J₀.toSubbrace.IsStrongLeftIdeal := J₀.isIdeal_toSubbrace.1
        have hJM_top : supStrongLeftIdeal hM_left hJ₀_strong = ⊤ := by
          refine hM_max _ (isLeftIdeal_supStrongLeftIdeal _ _) ?_
          rw [supStrongLeftIdeal_eq_sup]
          exact lt_of_le_of_ne le_sup_left fun heq ↦ hnot (heq ▸ le_sup_right)
        let M' : Subbrace A := M.map S.subtype
        have hM'_lt_S : M' < S := lt_of_le_of_ne (by rintro _ ⟨s, _, rfl⟩; exact s.2) fun heq ↦
          hM_ne (eq_top_iff.mpr fun s _ ↦ by
            have hsM' : (s : A) ∈ M' := by rw [heq]; exact s.2
            obtain ⟨t, ht, hEq⟩ := hsM'
            exact Subtype.ext hEq ▸ ht)
        have hM'N_top : M'.supIdeal N = ⊤ := by
          apply eq_top_iff.mpr; intro a _
          have ha_mem : a ∈ (S : Set A) + (N : Set A) := hSN_add ▸ Set.mem_univ a
          obtain ⟨s, hsS, n, hnN, rfl⟩ := Set.mem_add.mp ha_mem
          have hs_mem : (⟨s, hsS⟩ : S) ∈ (M : Set S) + (J₀ : Set S) := by
            have h1 : (⟨s, hsS⟩ : S) ∈
                ((supStrongLeftIdeal hM_left hJ₀_strong : Subbrace S) : Set S) :=
              hJM_top ▸ Subbrace.mem_top _
            rwa [coe_supStrongLeftIdeal_add hM_left hJ₀_strong] at h1
          obtain ⟨m, hmM, j, hjJ, hEq⟩ := Set.mem_add.mp hs_mem
          have hs_eq : s = m.1 + j.1 := congrArg Subtype.val hEq.symm
          rw [hs_eq, add_assoc]
          exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ⟨m, hmM, rfl⟩)
            (AddSubgroup.mem_sup_right (N.add_mem' hjJ.2 hnN))
        exact hM'_lt_S.not_ge (hSmin.2 hM'N_top hM'_lt_S.le)
      exact hM'_prop'.2 (hJ₀_le_X M' hM'_maxLeft)
    exact le_bot_iff.mp (hSN_le_Frat.trans hFrat.le)
  have hSF_top : S.supIdeal F = ⊤ := eq_top_iff.mpr fun a _ ↦ by
    have ha : a ∈ S.supIdeal N := hSN_eq ▸ Subbrace.mem_top a
    obtain ⟨s, hs, n, hn, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := S.toAddSubgroup) (t := N.toAddSubgroup)).mp ha
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hs) (AddSubgroup.mem_sup_right (hNF hn))
  have hSF_add : (S : Set A) + (F : Set A) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro a
    have ha : a ∈ S.supIdeal F := hSF_top ▸ Subbrace.mem_top a
    have hnorm := F.instNormalToAddSubgroup
    exact (AddSubgroup.add_normal S.toAddSubgroup F.toAddSubgroup) ▸ ha
  have hSF_ideal : (S ⊓ F.toSubbrace).IsIdeal :=
    isIdeal_inf_of_isAbelian_of_add_eq_univ hF_ab hSF_add
  by_contra hF_nle_N
  have hSF_ne_bot : S ⊓ F.toSubbrace ≠ ⊥ := by
    intro hSF_bot
    have hcard_helper : ∀ I : Ideal A, S.supIdeal I = ⊤ → S ⊓ I.toSubbrace = ⊥ →
        Nat.card A = Nat.card S * Nat.card I := fun I hsup hinf ↦ by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (α := A) I.toAddSubgroup
      have h2 := Nat.card_congr (S.quotientInfEquivSupQuotient I).toEquiv
      have hker : I.comap S.subtype = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        have hmem : x.1 ∈ S ⊓ I.toSubbrace := ⟨x.2, hx⟩
        rw [hinf] at hmem; exact Ideal.mem_bot.mpr (Subtype.ext hmem)
      have hq1 : Nat.card (S ⧸ (I.comap S.subtype).toAddSubgroup) = Nat.card S := by
        rw [hker, Ideal.toAddSubgroup_bot]
        exact Nat.card_congr (QuotientAddGroup.quotientBot (G := S)).toEquiv
      let qf : SkewLeftBraceHom (⊤ : Subbrace A) (A ⧸ I.toAddSubgroup) :=
        (Ideal.Quotient.mk I).comp (⊤ : Subbrace A).subtype
      have hqf_surj : Function.Surjective qf := fun q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective I q
        exact ⟨⟨a, Subbrace.mem_top a⟩, rfl⟩
      have hqf_ker : ∀ x : (⊤ : Subbrace A), qf x = 0 ↔ x ∈ I.comap (⊤ : Subbrace A).subtype :=
        fun x ↦ Ideal.Quotient.mk_eq_zero_iff I
      let eTop : (⊤ : Subbrace A) ⧸ (I.comap (⊤ : Subbrace A).subtype).toAddSubgroup ≃
          A ⧸ I.toAddSubgroup :=
        (Ideal.quotientEquivOfKerSurj (I.comap (⊤ : Subbrace A).subtype) qf
          hqf_ker hqf_surj).toEquiv
      rw [hsup] at h2
      have hq2 := Nat.card_congr eTop
      rw [h1, ← hq2, ← h2, hq1]; rfl
    have hN_card := hcard_helper N hSN_eq hSN_bot
    have hF_card := hcard_helper F hSF_top hSF_bot
    have hcard_eq : Nat.card (N : Set A) = Nat.card (F : Set A) := by
      simpa only [SetLike.coe_sort_coe] using
        mul_left_cancel₀ Nat.card_pos.ne' (hN_card.symm.trans hF_card)
    have hFN : (N : Set A) = (F : Set A) :=
      Set.Finite.eq_of_subset_of_card_le (Set.toFinite (F : Set A)) (fun _ h ↦ hNF h)
        (Nat.le_of_eq hcard_eq.symm)
    exact hF_nle_N (SetLike.coe_injective hFN).ge
  let SF : Ideal A := Ideal.ofSubbrace (S ⊓ F.toSubbrace) hSF_ideal
  have hSF_ne : SF ≠ ⊥ := fun hbot ↦ hSF_ne_bot (congrArg Ideal.toSubbrace hbot)
  obtain ⟨M, hM_le_SF, hM_min⟩ := Finite.exists_le_minimal (a := SF)
    (p := fun K : Ideal A ↦ K ≠ ⊥) hSF_ne
  have hM_atom : Ideal.IsMinimal M := ⟨hM_min.1, fun K hKM ↦ by
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · exact Or.inr (le_antisymm hKM (hM_min.2 hK hKM))⟩
  have hM_ab : IsAbelian M := isAbelian_of_le_isAbelian (fun _ h ↦ (hM_le_SF h).2) hF_ab
  have hMN : M ≤ N := le_sSup ⟨hM_atom, hM_ab⟩
  have hM_le_bot : M.toSubbrace ≤ S ⊓ N.toSubbrace := le_inf (fun _ h ↦ (hM_le_SF h).1) hMN
  rw [hSN_bot, le_bot_iff] at hM_le_bot
  exact hM_atom.ne_bot (Ideal.toSubbrace_injective hM_le_bot)

variable (A) in
/-- **Definition (L1008–1010)**: an element $b \in A$ is a **non-generator** of $A$ if for every
subbrace $S \le A$ such that $\langle b, S \rangle = A$, we already have $S = A$. -/
def IsNonGenerator (b : A) : Prop :=
  ∀ S : Subbrace A, Subbrace.closure (insert b (S : Set A)) = ⊤ → S = ⊤

variable (A) in
theorem isNonGenerator_def (b : A) :
    IsNonGenerator A b =
      (∀ S : Subbrace A, Subbrace.closure (insert b (S : Set A)) = ⊤ → S = ⊤) := by
  rfl

@[simp, grind =]
theorem isNonGenerator_iff {b : A} :
    IsNonGenerator A b ↔
      ∀ S : Subbrace A, Subbrace.closure (insert b (S : Set A)) = ⊤ → S = ⊤ := Iff.rfl

/-- **Theorem (L1012–1017)**: in a finite centrally nilpotent skew left brace $A$,
$\mathrm{Frat}(A)$ coincides with the set of all non-generators of $A$. -/
theorem mem_frattiniIdeal_iff_isNonGenerator [Finite A] [hA : IsCentrallyNilpotent A] (b : A) :
    b ∈ frattiniIdeal A ↔ IsNonGenerator A b := by
  have hloc : IsLocallyCentrallyNilpotent A :=
    @isCentrallyNilpotent_isLocallyCentrallyNilpotent A _ hA
  have hmax_iff : ∀ M : Subbrace A, IsMaximalLeftIdeal M ↔ IsMaximalSubbrace M := fun M ↦ by
    constructor
    · intro hM
      obtain ⟨hM_left, hM_ne, hM_max⟩ := isMaximalLeftIdeal_iff.mp hM
      refine isMaximalSubbrace_iff.mpr ⟨hM_ne, fun S hMS ↦ ?_⟩
      by_contra hSne
      obtain ⟨M₀, hSM₀, hM₀_max⟩ := Finite.exists_le_maximal (a := S)
        (p := fun T : Subbrace A ↦ T < ⊤) (lt_top_iff_ne_top.mpr hSne)
      have hM₀_coatom : IsMaximalSubbrace M₀ := isMaximalSubbrace_iff.mpr
        ⟨hM₀_max.1.ne, fun T hMT ↦ by
          by_contra hTne
          exact hMT.not_ge (hM₀_max.2 (lt_top_iff_ne_top.mpr hTne) hMT.le)⟩
      have hM₀_ideal : M₀.IsIdeal := hloc.maximalSubbrace_isIdeal hM₀_coatom
      have hM₀_top : M₀ = ⊤ := hM_max M₀ hM₀_ideal.1.isLeftIdeal (hMS.trans_le hSM₀)
      exact hM₀_max.1.ne hM₀_top
    · intro hM
      have hM_ideal : M.IsIdeal := hloc.maximalSubbrace_isIdeal hM
      have hM_coatom := isMaximalSubbrace_iff.mp hM
      exact isMaximalLeftIdeal_iff.mpr ⟨hM_ideal.1.isLeftIdeal, hM_coatom.1,
        fun T _ hMT ↦ hM_coatom.2 T hMT⟩
  have hFtop : fittingIdeal A = ⊤ := fittingIdeal_eq_top_of_isCentrallyNilpotent
  rw [mem_frattiniIdeal_iff, isNonGenerator_iff]
  simp_rw [hFtop, Ideal.mem_top, and_true, hmax_iff]
  constructor
  · intro hb S hcl
    by_contra hSne
    obtain ⟨M, hSM, hMmax⟩ := Finite.exists_le_maximal (a := S)
      (p := fun T : Subbrace A ↦ T < ⊤) (lt_top_iff_ne_top.mpr hSne)
    have hM_coatom : IsMaximalSubbrace M := isMaximalSubbrace_iff.mpr
      ⟨hMmax.1.ne, fun T hMT ↦ by
        by_contra hTne
        exact hMT.not_ge (hMmax.2 (lt_top_iff_ne_top.mpr hTne) hMT.le)⟩
    have hle : Subbrace.closure (insert b (S : Set A)) ≤ M :=
      Subbrace.closure_le.mpr (Set.insert_subset_iff.mpr ⟨hb M hM_coatom, hSM⟩)
    rw [hcl, top_le_iff] at hle
    exact hMmax.1.ne hle
  · intro hng M hM
    by_contra hbnM
    have hM_coatom := isMaximalSubbrace_iff.mp hM
    have htop : Subbrace.closure (insert b (M : Set A)) = ⊤ :=
      hM_coatom.2 _ (lt_of_le_of_ne (fun x hx ↦ Subbrace.subset_closure (Or.inr hx)) fun heq ↦
        hbnM (heq ▸ Subbrace.subset_closure (Set.mem_insert b _)))
    exact hM_coatom.1 (hng M htop)

end Gaschutz

/-! ### 3. Order-6 Counterexample Remark (L1020) -/

section OrderSixRemark

/-- Additive group carrier isomorphic to $S_3 \cong C_3 \rtimes C_2$, represented as pairs
`(rot, refl) : ZMod 3 × Bool` with `(r₁, s₁) + (r₂, s₂) = (r₁ + (-1)^{s₁} r₂, s₁ ⊕ s₂)`. -/
@[ext]
structure FrattiniOrder6Add where
  /-- Rotation component in $\mathbb{Z}/3\mathbb{Z}$. -/
  rot : ZMod 3
  /-- Reflection parity (`false` for rotations, `true` for reflections). -/
  refl : Bool
  deriving DecidableEq

instance : Fintype FrattiniOrder6Add :=
  Fintype.ofEquiv (ZMod 3 × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun a ↦ (a.rot, a.refl)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance : Zero FrattiniOrder6Add := ⟨⟨0, false⟩⟩

instance : Add FrattiniOrder6Add :=
  ⟨fun a b ↦ ⟨a.rot + cond a.refl (-b.rot) b.rot, a.refl != b.refl⟩⟩

instance : Neg FrattiniOrder6Add :=
  ⟨fun a ↦ ⟨cond a.refl a.rot (-a.rot), a.refl⟩⟩

instance : Sub FrattiniOrder6Add := ⟨fun a b ↦ a + -b⟩

instance : AddGroup FrattiniOrder6Add where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg _ _ := rfl

@[simp, grind =]
theorem frattiniOrder6Add_zero_rot : (0 : FrattiniOrder6Add).rot = 0 := rfl

@[simp, grind =]
theorem frattiniOrder6Add_zero_refl : (0 : FrattiniOrder6Add).refl = false := rfl

@[simp, grind =]
theorem frattiniOrder6Add_add_rot (a b : FrattiniOrder6Add) :
    (a + b).rot = a.rot + cond a.refl (-b.rot) b.rot := rfl

@[simp, grind =]
theorem frattiniOrder6Add_add_refl (a b : FrattiniOrder6Add) :
    (a + b).refl = (a.refl != b.refl) := rfl

@[simp, grind =]
theorem frattiniOrder6Add_neg_rot (a : FrattiniOrder6Add) :
    (-a).rot = cond a.refl a.rot (-a.rot) := rfl

@[simp, grind =]
theorem frattiniOrder6Add_neg_refl (a : FrattiniOrder6Add) :
    (-a).refl = a.refl := rfl

/-- Left action homomorphism $\lambda : C_6 \to \mathrm{Aut}(S_3, +)$ sending generator $1$ to the
inner automorphism conjugating by $(1, \mathrm{false})$ (i.e. shifting reflection rotations by
$k \bmod 3$). -/
@[expose] def frattiniOrder6Action :
    Multiplicative (ZMod 6) →* Multiplicative (AddAut FrattiniOrder6Add) where
  toFun c := Multiplicative.ofAdd
    { toFun := fun a ↦ ⟨a.rot + cond a.refl (c.toAdd.val : ZMod 3) 0, a.refl⟩
      invFun := fun a ↦ ⟨a.rot - cond a.refl (c.toAdd.val : ZMod 3) 0, a.refl⟩
      left_inv := fun a ↦ by
        have h : ∀ (k : ZMod 6) (x : FrattiniOrder6Add),
            (⟨(⟨x.rot + cond x.refl (k.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add).rot -
              cond x.refl (k.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add) = x := by decide
        exact h c.toAdd a
      right_inv := fun a ↦ by
        have h : ∀ (k : ZMod 6) (x : FrattiniOrder6Add),
            (⟨(⟨x.rot - cond x.refl (k.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add).rot +
              cond x.refl (k.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add) = x := by decide
        exact h c.toAdd a
      map_add' := fun a b ↦ by
        have h : ∀ (k : ZMod 6) (x y : FrattiniOrder6Add),
            (⟨(x + y).rot + cond (x + y).refl (k.val : ZMod 3) 0, (x + y).refl⟩ :
              FrattiniOrder6Add) =
            (⟨x.rot + cond x.refl (k.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add) +
              ⟨y.rot + cond y.refl (k.val : ZMod 3) 0, y.refl⟩ := by decide
        exact h c.toAdd a b }
  map_one' := Multiplicative.toAdd.injective (AddEquiv.ext (by decide))
  map_mul' c d := Multiplicative.toAdd.injective <| AddEquiv.ext <| by
    have h : ∀ (k₁ k₂ : ZMod 6) (x : FrattiniOrder6Add),
        (⟨x.rot + cond x.refl ((k₁ + k₂).val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add) =
        ⟨(⟨x.rot + cond x.refl (k₂.val : ZMod 3) 0, x.refl⟩ : FrattiniOrder6Add).rot +
          cond x.refl (k₁.val : ZMod 3) 0, x.refl⟩ := by decide
    exact h c.toAdd d.toAdd

@[simp, grind =]
theorem frattiniOrder6Action_apply_rot (c : Multiplicative (ZMod 6)) (a : FrattiniOrder6Add) :
    ((frattiniOrder6Action c).toAdd a).rot = a.rot + cond a.refl (c.toAdd.val : ZMod 3) 0 := rfl

@[simp, grind =]
theorem frattiniOrder6Action_apply_refl (c : Multiplicative (ZMod 6)) (a : FrattiniOrder6Add) :
    ((frattiniOrder6Action c).toAdd a).refl = a.refl := rfl

private def frattiniOrder6Forward (k : ZMod 6) : FrattiniOrder6Add :=
  match k.val with
  | 0 => ⟨0, false⟩
  | 1 => ⟨0, true⟩
  | 2 => ⟨2, false⟩
  | 3 => ⟨1, true⟩
  | 4 => ⟨1, false⟩
  | _ => ⟨2, true⟩

private def frattiniOrder6Inverse (a : FrattiniOrder6Add) : ZMod 6 :=
  cond a.refl ((2 * a.rot.val + 1 : ℕ) : ZMod 6) ((4 * a.rot.val : ℕ) : ZMod 6)

/-- Underlying bijection $\delta : C_6 \xrightarrow{\sim} S_3$ for the order-$6$ skew left brace
with $(B, +) \cong S_3$ and $(B, \cdot) \cong C_6$. -/
def frattiniOrder6Equiv : Multiplicative (ZMod 6) ≃ FrattiniOrder6Add where
  toFun c := frattiniOrder6Forward c.toAdd
  invFun a := Multiplicative.ofAdd (frattiniOrder6Inverse a)
  left_inv c := Multiplicative.toAdd.injective <|
    (by decide : ∀ k : ZMod 6, frattiniOrder6Inverse (frattiniOrder6Forward k) = k) c.toAdd
  right_inv := by decide

/-- Bijective $1$-cocycle $\delta : C_6 \xrightarrow{\sim} S_3$ inducing the skew left brace of
order $6$ with $(B, +) \cong S_3$ and $(B, \cdot) \cong C_6$ (L1020). -/
def frattiniOrder6Cocycle :
    SkewLeftBrace.BijectiveCocycle FrattiniOrder6Add (Multiplicative (ZMod 6)) where
  action := frattiniOrder6Action
  toEquiv := frattiniOrder6Equiv
  map_mul' c d :=
    (by decide : ∀ k₁ k₂ : ZMod 6,
      frattiniOrder6Forward (k₁ + k₂) =
        frattiniOrder6Forward k₁ +
          (frattiniOrder6Action (Multiplicative.ofAdd k₁)).toAdd (frattiniOrder6Forward k₂))
      c.toAdd d.toAdd

/-- The skew left brace $B$ of order $6$ with $(B, +) \cong S_3$ and $(B, \cdot) \cong C_6$
discussed in the remark at L1020. -/
abbrev FrattiniOrder6Brace : Type :=
  SkewLeftBrace.CocycleBrace frattiniOrder6Cocycle

private def frattiniOrder6MidAdd : AddSubgroup FrattiniOrder6Add where
  carrier := {a : FrattiniOrder6Add | a.refl = false}
  zero_mem' := rfl
  add_mem' := by decide
  neg_mem' := by decide

private def frattiniOrder6MidMul : Subgroup (Multiplicative (ZMod 6)) where
  carrier := {c : Multiplicative (ZMod 6) | c.toAdd.val % 2 = 0}
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide

private def frattiniOrder6MidSubbrace : Subbrace FrattiniOrder6Brace :=
  CocycleBrace.subbraceOfSubgroup frattiniOrder6Cocycle frattiniOrder6MidAdd frattiniOrder6MidMul
    (fun c ↦ (by decide : ∀ k : ZMod 6,
      k.val % 2 = 0 ↔ (frattiniOrder6Forward k).refl = false) c.toAdd)

private lemma isIdeal_frattiniOrder6MidSubbrace : frattiniOrder6MidSubbrace.IsIdeal := by
  rw [Subbrace.isIdeal_iff_star_mem]
  refine ⟨⟨?_, ⟨?_⟩⟩, ?_⟩
  · rw [CocycleBrace.isLeftIdeal_iff_action_mem]
    intro c x hx
    exact (by decide : ∀ (c : Multiplicative (ZMod 6)) (v : FrattiniOrder6Add),
      v.refl = false → ((frattiniOrder6Action c).toAdd v).refl = false) c x.toAdd hx
  · intro n hn g
    exact (by decide : ∀ u v : FrattiniOrder6Add,
      u.refl = false → (v + u + -v).refl = false) n.toAdd g.toAdd hn
  · intro x hx a
    change (star x a).toAdd.refl = false
    rw [CocycleBrace.star_toAdd]
    exact (by decide : ∀ u v : FrattiniOrder6Add,
      u.refl = false →
        ((frattiniOrder6Action (Multiplicative.ofAdd (frattiniOrder6Inverse u))).toAdd v -
          v).refl = false)
      x.toAdd a.toAdd hx

/-- The unique non-zero proper left ideal $M$ of `FrattiniOrder6Brace`, of order $3$ (corresponding
to the rotation subgroup $A_3 \trianglelefteq S_3$ and index-$2$ subgroup $\{0, 2, 4\} \le C_6$). -/
def frattiniOrder6Mid : Ideal FrattiniOrder6Brace :=
  Ideal.ofSubbrace frattiniOrder6MidSubbrace isIdeal_frattiniOrder6MidSubbrace

@[simp, grind =]
theorem mem_frattiniOrder6Mid_iff {x : FrattiniOrder6Brace} :
    x ∈ frattiniOrder6Mid ↔ x.toAdd.refl = false := Iff.rfl

/-- `FrattiniOrder6Brace` has order $6$. -/
theorem card_frattiniOrder6Brace : Nat.card FrattiniOrder6Brace = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- The ideal `frattiniOrder6Mid` has order $3$. -/
theorem card_frattiniOrder6Mid : Nat.card frattiniOrder6Mid = 3 := by
  have e : frattiniOrder6Mid ≃ {v : FrattiniOrder6Add // v.refl = false} :=
    ⟨fun x ↦ ⟨x.1.toAdd, x.2⟩, fun v ↦ ⟨CocycleBrace.ofAdd v.1, v.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- `frattiniOrder6Mid` is an abelian (hence centrally nilpotent) skew left brace. -/
theorem isAbelian_frattiniOrder6Mid : IsAbelian frattiniOrder6Mid := by
  rw [isAbelian_iff_socle_eq_top, eq_top_iff]
  intro x _
  rw [mem_socle_iff]
  refine ⟨fun y ↦ Subtype.ext (CocycleBrace.ext ?_), fun y ↦ Subtype.ext ?_⟩
  · change (lambdaFun x.1 y.1).toAdd = y.1.toAdd
    rw [CocycleBrace.lambdaFun_toAdd]
    exact (by decide : ∀ u v : FrattiniOrder6Add, u.refl = false → v.refl = false →
      (frattiniOrder6Action (Multiplicative.ofAdd (frattiniOrder6Inverse u))).toAdd v = v)
      x.1.toAdd y.1.toAdd x.2 y.2
  · exact CocycleBrace.ext ((by decide : ∀ u v : FrattiniOrder6Add,
      u.refl = false → v.refl = false → u + v = v + u) x.1.toAdd y.1.toAdd x.2 y.2)

/-- `frattiniOrder6Mid` is the unique non-zero proper left ideal of `FrattiniOrder6Brace`
(L1020). -/
theorem frattiniOrder6_unique_nonempty_proper_leftIdeal :
    ∀ L : Subbrace FrattiniOrder6Brace,
      L.IsLeftIdeal → L ≠ ⊥ → L ≠ ⊤ → L = frattiniOrder6Mid.toSubbrace := by
  intro L hL_left hL_ne_bot hL_ne_top
  have hle : L ≤ frattiniOrder6Mid.toSubbrace := by
    intro x hx
    rw [Ideal.mem_toSubbrace, mem_frattiniOrder6Mid_iff]
    by_cases hrefl : x.toAdd.refl = false
    · exact hrefl
    · exfalso
      have hrefl_true : x.toAdd.refl = true := Bool.eq_true_of_not_eq_false hrefl
      have hact : ∀ c : Multiplicative (ZMod 6),
          CocycleBrace.ofAdd ((frattiniOrder6Action c).toAdd x.toAdd) ∈ L := fun c ↦
        (CocycleBrace.isLeftIdeal_iff_action_mem L).mp hL_left c x hx
      have hgen : ∀ u v : FrattiniOrder6Add, u.refl = true →
          ∃ c₁ c₂ : Multiplicative (ZMod 6),
            (frattiniOrder6Action c₁).toAdd u = v ∨
              (frattiniOrder6Action c₁).toAdd u + (frattiniOrder6Action c₂).toAdd u = v := by
        decide
      apply hL_ne_top
      refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨c₁, c₂, hcase⟩ := hgen x.toAdd y.toAdd hrefl_true
      rcases hcase with h1 | h2
      · have hy : y = CocycleBrace.ofAdd ((frattiniOrder6Action c₁).toAdd x.toAdd) :=
          CocycleBrace.ext h1.symm
        exact hy ▸ hact c₁
      · have hy : y = CocycleBrace.ofAdd ((frattiniOrder6Action c₁).toAdd x.toAdd) +
            CocycleBrace.ofAdd ((frattiniOrder6Action c₂).toAdd x.toAdd) :=
          CocycleBrace.ext h2.symm
        exact hy ▸ L.add_mem' (hact c₁) (hact c₂)
  refine le_antisymm hle ?_
  have hex : ∃ x ∈ L, x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hL_ne_bot
    ext y
    simp only [Subbrace.mem_bot]
    exact ⟨fun hy ↦ hnone y hy, fun hy0 ↦ hy0 ▸ L.zero_mem'⟩
  obtain ⟨x, hxL, hx0⟩ := hex
  have hxrefl : x.toAdd.refl = false := hle hxL
  have hxadd0 : x.toAdd ≠ 0 := fun h0 ↦ hx0 (CocycleBrace.ext h0)
  have hspan : ∀ u v : FrattiniOrder6Add, u.refl = false → u ≠ 0 → v.refl = false →
      v = 0 ∨ v = u ∨ v = u + u := by
    decide
  intro y hy
  rcases hspan x.toAdd y.toAdd hxrefl hxadd0 hy with h0 | h1 | h2
  · exact (CocycleBrace.ext h0 : y = 0) ▸ L.zero_mem'
  · exact (CocycleBrace.ext h1 : y = x) ▸ hxL
  · exact (CocycleBrace.ext h2 : y = x + x) ▸ L.add_mem' hxL hxL

/-- `FrattiniOrder6Brace` is not centrally nilpotent (its additive group is $S_3$, which is not
nilpotent). -/
theorem not_isCentrallyNilpotent_frattiniOrder6Brace :
    ¬ IsCentrallyNilpotent FrattiniOrder6Brace := fun hcn ↦ by
  have hnil : Group.IsNilpotent (Multiplicative FrattiniOrder6Brace) :=
    IsCentrallyNilpotent.isNilpotent_addGroup (A := FrattiniOrder6Brace)
  let x : Multiplicative FrattiniOrder6Brace :=
    Multiplicative.ofAdd (CocycleBrace.ofAdd ⟨1, false⟩)
  let y : Multiplicative FrattiniOrder6Brace :=
    Multiplicative.ofAdd (CocycleBrace.ofAdd ⟨0, true⟩)
  have hcomm : ⁅y, x⁆ = x := by
    apply Multiplicative.toAdd.injective
    apply CocycleBrace.ext
    change (y * x * y⁻¹ * x⁻¹).toAdd.toAdd = (⟨1, false⟩ : FrattiniOrder6Add)
    simp only [toAdd_mul, toAdd_inv, CocycleBrace.toAdd_add, CocycleBrace.toAdd_neg]
    decide
  have hmem : ∀ n : ℕ,
      x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (Multiplicative FrattiniOrder6Brace)) n :=
    fun n ↦ by
      induction n with
      | zero => exact Subgroup.mem_top x
      | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        have hxy : ⁅x, y⁆ ∈
            ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (Multiplicative FrattiniOrder6Brace)) n,
              (⊤ : Subgroup (Multiplicative FrattiniOrder6Brace))⁆ :=
          Subgroup.commutator_mem_commutator ih (Subgroup.mem_top y)
        have hinv : ⁅x, y⁆⁻¹ = x := by rw [commutatorElement_inv, hcomm]
        exact hinv ▸ Subgroup.inv_mem _ hxy
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hx1 : x = 1 := Subgroup.mem_bot.mp (hn ▸ hmem n)
  have h := congrArg (fun z : Multiplicative FrattiniOrder6Brace ↦ z.toAdd.toAdd) hx1
  change (⟨1, false⟩ : FrattiniOrder6Add) = 0 at h
  revert h; decide

/-- In `FrattiniOrder6Brace`, the Fitting ideal equals `frattiniOrder6Mid` (which is abelian, hence
centrally nilpotent). -/
theorem fittingIdeal_frattiniOrder6_eq_mid :
    fittingIdeal FrattiniOrder6Brace = frattiniOrder6Mid := by
  have hle : frattiniOrder6Mid ≤ fittingIdeal FrattiniOrder6Brace :=
    le_fittingIdeal (isBCentrallyNilpotent_of_isAbelian isAbelian_frattiniOrder6Mid)
  have hne_bot : (fittingIdeal FrattiniOrder6Brace).toSubbrace ≠ ⊥ := fun hbot ↦ by
    have hm : (CocycleBrace.ofAdd ⟨1, false⟩ : FrattiniOrder6Brace) ∈
        (⊥ : Subbrace FrattiniOrder6Brace) := by
      rw [← hbot]
      exact hle (mem_frattiniOrder6Mid_iff.mpr rfl)
    have h0 := congrArg CocycleBrace.toAdd (Subbrace.mem_bot.mp hm)
    change (⟨1, false⟩ : FrattiniOrder6Add) = 0 at h0
    revert h0; decide
  have hne_top : (fittingIdeal FrattiniOrder6Brace).toSubbrace ≠ ⊤ := fun htop ↦ by
    have hfit_top : fittingIdeal FrattiniOrder6Brace = ⊤ :=
      Ideal.toSubbrace_injective (htop.trans Ideal.toSubbrace_top.symm)
    have hnil : IsBCentrallyNilpotent (fittingIdeal FrattiniOrder6Brace) :=
      isBCentrallyNilpotent_fittingIdeal_of_finite
    exact not_isCentrallyNilpotent_frattiniOrder6Brace
      (isBCentrallyNilpotent_top_iff.mp (by rw [← hfit_top]; exact hnil))
  exact Ideal.toSubbrace_injective
    (frattiniOrder6_unique_nonempty_proper_leftIdeal
      (fittingIdeal FrattiniOrder6Brace).toSubbrace
      (fittingIdeal FrattiniOrder6Brace).isIdeal_toSubbrace.1.isLeftIdeal hne_bot hne_top)

/-- In `FrattiniOrder6Brace`, `frattiniOrder6Mid` is the unique maximal left ideal, so
`frattiniIdeal FrattiniOrder6Brace = frattiniOrder6Mid` (L1020). -/
theorem frattiniIdeal_frattiniOrder6_eq_mid :
    frattiniIdeal FrattiniOrder6Brace = frattiniOrder6Mid := by
  have hmid_ne_bot : frattiniOrder6Mid.toSubbrace ≠ ⊥ := fun hbot ↦ by
    have hm : (CocycleBrace.ofAdd ⟨1, false⟩ : FrattiniOrder6Brace) ∈
        (⊥ : Subbrace FrattiniOrder6Brace) := by
      rw [← hbot]
      exact mem_frattiniOrder6Mid_iff.mpr rfl
    have h0 := congrArg CocycleBrace.toAdd (Subbrace.mem_bot.mp hm)
    change (⟨1, false⟩ : FrattiniOrder6Add) = 0 at h0
    revert h0; decide
  have hmid_ne_top : frattiniOrder6Mid.toSubbrace ≠ ⊤ := fun htop ↦ by
    have hm : (CocycleBrace.ofAdd ⟨0, true⟩ : FrattiniOrder6Brace) ∈
        frattiniOrder6Mid.toSubbrace := by
      rw [htop]
      exact Subbrace.mem_top _
    change (⟨0, true⟩ : FrattiniOrder6Add).refl = false at hm
    revert hm; decide
  apply Ideal.toSubbrace_injective
  apply le_antisymm
  · rw [toSubbrace_frattiniIdeal, frattiniSubbrace_def, fittingIdeal_frattiniOrder6_eq_mid]
    exact inf_le_right
  · intro x hx
    rw [toSubbrace_frattiniIdeal, mem_frattiniSubbrace_iff, fittingIdeal_frattiniOrder6_eq_mid]
    refine ⟨fun L hL ↦ ?_, hx⟩
    obtain ⟨hL_left, hL_ne_top, hL_max⟩ := isMaximalLeftIdeal_iff.mp hL
    have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ by
      have hlt : L < frattiniOrder6Mid.toSubbrace := by
        rw [hbot]
        exact lt_of_le_of_ne bot_le (Ne.symm hmid_ne_bot)
      exact hmid_ne_top
        (hL_max frattiniOrder6Mid.toSubbrace
          frattiniOrder6Mid.isIdeal_toSubbrace.1.isLeftIdeal hlt)
    have hLeq := frattiniOrder6_unique_nonempty_proper_leftIdeal L hL_left hL_ne_bot hL_ne_top
    rw [hLeq]
    exact hx

/-- The quotient `FrattiniOrder6Brace ⧸ (frattiniIdeal FrattiniOrder6Brace).toAddSubgroup` has
order $2$. -/
theorem card_frattiniOrder6_quotient :
    Nat.card (FrattiniOrder6Brace ⧸ (frattiniIdeal FrattiniOrder6Brace).toAddSubgroup) = 2 := by
  rw [frattiniIdeal_frattiniOrder6_eq_mid]
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (α := FrattiniOrder6Brace) frattiniOrder6Mid.toAddSubgroup
  change Nat.card FrattiniOrder6Brace =
    Nat.card (FrattiniOrder6Brace ⧸ frattiniOrder6Mid.toAddSubgroup) *
      Nat.card frattiniOrder6Mid at h
  rw [card_frattiniOrder6Brace, card_frattiniOrder6Mid] at h
  omega

/-- The quotient `FrattiniOrder6Brace ⧸ (frattiniIdeal FrattiniOrder6Brace).toAddSubgroup` is
centrally nilpotent (being abelian of order $2$). -/
theorem isCentrallyNilpotent_frattiniOrder6_quotient :
    IsCentrallyNilpotent
      (FrattiniOrder6Brace ⧸ (frattiniIdeal FrattiniOrder6Brace).toAddSubgroup) := by
  rw [frattiniIdeal_frattiniOrder6_eq_mid]
  have hab : IsAbelian (⊤ : Ideal (FrattiniOrder6Brace ⧸ frattiniOrder6Mid.toAddSubgroup)) := by
    rw [isAbelian_iff_socle_eq_top, eq_top_iff]
    intro x _
    rw [mem_socle_iff]
    refine ⟨fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
    · change lambdaFun x.1 y.1 = y.1
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective frattiniOrder6Mid x.1
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective frattiniOrder6Mid y.1
      rw [← ha, ← hb, lambdaFun_eq_star_add, ← SkewLeftBraceHom.map_star,
        (Ideal.Quotient.mk_eq_zero_iff frattiniOrder6Mid).mpr _, zero_add]
      rw [mem_frattiniOrder6Mid_iff, CocycleBrace.star_toAdd]
      exact (by decide : ∀ u v : FrattiniOrder6Add,
        ((frattiniOrder6Action (Multiplicative.ofAdd (frattiniOrder6Inverse u))).toAdd v -
          v).refl = false) a.toAdd b.toAdd
    · change x.1 + y.1 = y.1 + x.1
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective frattiniOrder6Mid x.1
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective frattiniOrder6Mid y.1
      rw [← ha, ← hb, ← map_add, ← map_add]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change (a + b - (b + a)).toAdd.refl = false
      exact (by decide : ∀ u v : FrattiniOrder6Add,
        (u + v - (v + u)).refl = false) a.toAdd b.toAdd
  exact isBCentrallyNilpotent_top_iff.mp (isBCentrallyNilpotent_of_isAbelian hab)

/-- **Remark (L1020)**: there exists a finite skew left brace $B$ of order $6$ in which
$\mathrm{Fit}(B) = \mathrm{Frat}(B)$ is the unique non-zero proper left ideal of $B$ and has
order $3$, such that $B / \mathrm{Frat}(B)$ is centrally nilpotent yet $B$ is not centrally
nilpotent, and $3 \mid |B|$ while $3 \nmid |B / \mathrm{Frat}(B)|$. -/
theorem frattiniOrder6_non_group_analogues :
    ∃ (B : Type) (_ : SkewLeftBrace B) (_ : Finite B),
      Nat.card B = 6 ∧
      fittingIdeal B = frattiniIdeal B ∧
      Nat.card (frattiniIdeal B) = 3 ∧
      (∀ L : Subbrace B,
        L.IsLeftIdeal → L ≠ ⊥ → L ≠ ⊤ → L = (frattiniIdeal B).toSubbrace) ∧
      IsCentrallyNilpotent (B ⧸ (frattiniIdeal B).toAddSubgroup) ∧
      ¬ IsCentrallyNilpotent B ∧
      3 ∣ Nat.card B ∧
      ¬ (3 ∣ Nat.card (B ⧸ (frattiniIdeal B).toAddSubgroup)) :=
  ⟨FrattiniOrder6Brace, inferInstance, inferInstance,
    card_frattiniOrder6Brace,
    fittingIdeal_frattiniOrder6_eq_mid.trans frattiniIdeal_frattiniOrder6_eq_mid.symm,
    by rw [frattiniIdeal_frattiniOrder6_eq_mid]; exact card_frattiniOrder6Mid,
    fun L hL hbot htop ↦
      (frattiniOrder6_unique_nonempty_proper_leftIdeal L hL hbot htop).trans
        (congrArg Ideal.toSubbrace frattiniIdeal_frattiniOrder6_eq_mid.symm),
    isCentrallyNilpotent_frattiniOrder6_quotient,
    not_isCentrallyNilpotent_frattiniOrder6Brace,
    by rw [card_frattiniOrder6Brace]; decide,
    by rw [card_frattiniOrder6_quotient]; decide⟩

end OrderSixRemark

end Papers.arxiv_2310_07474
