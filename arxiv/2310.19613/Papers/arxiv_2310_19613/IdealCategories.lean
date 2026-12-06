module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, A Anju, "Normal categories of
   normed algebra of finite rank bounded operators", arXiv:2310.19613,
   https://arxiv.org/abs/2310.19613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.RightIdealCategory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_19613.FiniteRankAlgebra

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ideal Categories $\mathscr{L}(\mathcal{S})$ and $\mathscr{R}(\mathcal{S})$ of Finite-Rank Ops

This module formalizes Lemma 2.1(5) and the remaining results of Section 3 of Romeo and Anju
(`arXiv:2310.19613`):

1. **Retractions of inclusions in $\mathscr{L}(S)$** (`retraction_incl_mkObj_iff`): Lemma 2.1(5)
   characterizing retractions of $j = \rho(e, e, f)$ in `Semigroup.LeftIdealCat S` via
   $g \in E(L_e) \cap \omega(f)$.
2. **Object and morphism identifications** (`leftIdealObj`, `rightIdealObj`, `SubspaceHomOp`,
   `leftIdealHomEquiv`, `rightIdealHomEquiv`): Lemmas 3.2 and 3.3 identifying
   $\mathbf{v}\mathscr{L}(\mathcal{S})$, $\mathbf{v}\mathscr{R}(\mathcal{S})$,
   $\mathcal{S} P_M = \{T \in \mathcal{S} : R(T) \subseteq M\}$,
   $P_M \mathcal{S} = \{T \in \mathcal{S} : M^\perp \subseteq Z(T)\}$, and hom-sets.
3. **Normed-space structure on hom-sets** (`instNormedAddCommGroupLeftIdealHom`,
   `instNormedSpaceLeftIdealHom`, `instNormedAddCommGroupRightIdealHom`,
   `instNormedSpaceRightIdealHom`, `opNorm_leftIdealHom_eq`, `opNorm_rightIdealHom_eq`):
   Propositions 3.1 and 3.2 proving $\lVert \rho(P_M, T, P_N) \rVert = \lVert T \rVert$ and
   $\lVert \lambda(P_M, T, P_N) \rVert = \lVert T \rVert$.
4. **Inclusions, retractions, isomorphisms, and normal factorizations**
   (`leftIdeal_unique_retraction_norm_le_one`, `leftIdeal_unique_retraction_norm_eq_one`,
   `exists_leftIdeal_no_norm_one_retraction_at_bot`, `leftIdeal_isIso_iff`,
   `leftIdeal_normal_factorization`, and their duals for $\mathscr{R}(\mathcal{S})$):
   Propositions 3.3, 3.4, and 3.5, including explicit counterexamples at $M = \{0\}$ for the
   unit-norm retraction claim.
5. **Concrete finite-dimensional examples** (`example_3_1_plane_projections`,
   `example_3_2_r3_subspaces`): Examples 3.1 and 3.2 on $\mathbb{R}^2$ and $\mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2310_19613.retraction_incl_mkObj_iff`
- `Papers.arxiv_2310_19613.leftIdealObj`
- `Papers.arxiv_2310_19613.rightIdealObj`
- `Papers.arxiv_2310_19613.SubspaceHomOp`
- `Papers.arxiv_2310_19613.leftIdealHomEquiv`
- `Papers.arxiv_2310_19613.rightIdealHomEquiv`
- `Papers.arxiv_2310_19613.opNorm_leftIdealHom_eq`
- `Papers.arxiv_2310_19613.opNorm_rightIdealHom_eq`
- `Papers.arxiv_2310_19613.leftIdeal_unique_retraction_norm_le_one`
- `Papers.arxiv_2310_19613.leftIdeal_unique_retraction_norm_eq_one`
- `Papers.arxiv_2310_19613.exists_leftIdeal_no_norm_one_retraction_at_bot`
- `Papers.arxiv_2310_19613.leftIdeal_isIso_iff`
- `Papers.arxiv_2310_19613.leftIdeal_normal_factorization`
- `Papers.arxiv_2310_19613.rightIdeal_unique_retraction_norm_le_one`
- `Papers.arxiv_2310_19613.rightIdeal_unique_retraction_norm_eq_one`
- `Papers.arxiv_2310_19613.exists_rightIdeal_no_norm_one_retraction_at_bot`
- `Papers.arxiv_2310_19613.rightIdeal_isIso_iff`
- `Papers.arxiv_2310_19613.rightIdeal_normal_factorization`
- `Papers.arxiv_2310_19613.example_3_1_plane_projections`
- `Papers.arxiv_2310_19613.example_3_2_r3_subspaces`

## Source correspondence

- `main.tex` (Section 2, line 117; Section 3, lines 161–252):
  - Lemma 2.1(5) (line 117): `retraction_incl_mkObj_iff`
  - Lemma 3.2 (lines 162–169): `exists_leftIdealObj`, `mem_leftIdealObj_iff`, `leftIdealHomEquiv`
  - Examples 3.1–3.2 (lines 170–187): `example_3_1_plane_projections`, `example_3_2_r3_subspaces`
  - Lemma 3.3 (lines 191–198): `exists_rightIdealObj`, `mem_rightIdealObj_iff`, `rightIdealHomEquiv`
  - Propositions 3.1–3.2 (lines 208–220): `instNormedAddCommGroupLeftIdealHom`,
    `instNormedSpaceLeftIdealHom`, `opNorm_leftIdealHom_eq`,
    `instNormedAddCommGroupRightIdealHom`, `instNormedSpaceRightIdealHom`, `opNorm_rightIdealHom_eq`
  - Proposition 3.3 (lines 223–233): `leftIdeal_unique_retraction_norm_le_one`,
    `leftIdeal_unique_retraction_norm_eq_one`, `exists_leftIdeal_no_norm_one_retraction_at_bot`
  - Proposition 3.4 (lines 236–240): `leftIdeal_isIso_iff`, `leftIdeal_normal_factorization`
  - Proposition 3.5 (lines 243–251): `rightIdeal_subLE_iff`,
    `rightIdeal_unique_retraction_norm_le_one`, `rightIdeal_unique_retraction_norm_eq_one`,
    `exists_rightIdeal_no_norm_one_retraction_at_bot`, `rightIdeal_isIso_iff`,
    `rightIdeal_normal_factorization`
-/

public section

namespace Papers.arxiv_2310_19613

open CategoryTheory Semigroup

section Lemma21Part5

variable {S : Type*} [Semigroup S]

/-- **Lemma 2.1(5)**: If $S e \subseteq S f$ for idempotents $e, f \in E(S)$, then
$j = \rho(e, e, f)$ is the inclusion $S e \to S f$, and a morphism $q : S f \to S e$ is a retraction
of $j$ if and only if $q = \rho(f, g, e)$ for some idempotent $g \in E(L_e) \cap \omega(f)$
(meaning $g^2 = g$, $g \mathrel{\mathscr{L}} e$, and $f g = g f = g$). -/
theorem retraction_incl_mkObj_iff {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : subLE (LeftIdealCat.mkObj he) (LeftIdealCat.mkObj hf))
    (q : LeftIdealCat.mkObj hf ⟶ LeftIdealCat.mkObj he) :
    incl h ≫ q = 𝟙 (LeftIdealCat.mkObj he) ↔
      ∃ (g : S) (_ : IsIdempotentElem g) (hfg : f * g * e = g),
        GreenL g e ∧ (f * g = g ∧ g * f = g) ∧
          q = LeftIdealCat.rMor hf he g hfg := by
  have hef : e * f = e :=
    hf.mul_eq_left_of_greenLLE ((LeftIdealCat.subLE_mkObj_iff he hf).mp h)
  constructor
  · intro hq
    set u := LeftIdealCat.homVal hf he q
    have hu : f * u * e = u := LeftIdealCat.homVal_spec hf he q
    have hq_eq : LeftIdealCat.rMor hf he u hu = q := LeftIdealCat.rMor_homVal hf he q
    have hcomp := hq
    rw [← hq_eq, LeftIdealCat.incl_mkObj_eq_rMor he hf h, LeftIdealCat.rMor_comp_rMor,
      ← LeftIdealCat.rMor_self he, LeftIdealCat.rMor_eq_rMor_same_iff] at hcomp
    have hfu : f * u = u := by
      calc f * u = f * (f * u * e) := by rw [hu]
        _ = (f * f) * u * e := by simp only [mul_assoc]
        _ = u := by rw [hf.eq, hu]
    have hue : u * e = u := by
      calc u * e = (f * u * e) * e := by rw [hu]
        _ = f * u * (e * e) := by simp only [mul_assoc]
        _ = u := by rw [he.eq, hu]
    have hu_idem : IsIdempotentElem u := by
      calc u * u = (u * e) * u := by rw [hue]
        _ = u * (e * u) := by simp only [mul_assoc]
        _ = u := by rw [hcomp, hue]
    have huf : u * f = u := by
      calc u * f = (u * e) * f := by rw [hue]
        _ = u * (e * f) := by simp only [mul_assoc]
        _ = u := by rw [hef, hue]
    exact ⟨u, hu_idem, hu, ⟨hue ▸ greenLLE_mul_left u e, hcomp ▸ greenLLE_mul_left e u⟩,
      ⟨hfu, huf⟩, hq_eq.symm⟩
  · rintro ⟨g, hg, hfg, hLge, _, rfl⟩
    have heg : e * g = e := hg.mul_eq_left_of_greenLLE hLge.2
    rw [LeftIdealCat.incl_mkObj_eq_rMor he hf h, LeftIdealCat.rMor_comp_rMor,
      ← LeftIdealCat.rMor_self he, LeftIdealCat.rMor_eq_rMor_same_iff]
    exact heg

end Lemma21Part5

section SubspaceRestrict

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Restriction $T|_M : M \to N$ of an operator $T \in \mathcal{S}$ with $R(T) \subseteq N$. -/
@[expose, nolint defsWithUnderscore]
def restrictToSubspace (M N : Submodule 𝕜 H) {T : FiniteRankOp 𝕜 H}
    (hrng : T.range ≤ N) : M →ₗ[𝕜] N :=
  ((T.toOp : H →ₗ[𝕜] H).domRestrict M).codRestrict N fun m ↦ hrng ⟨m.1, rfl⟩

@[simp, grind =]
theorem restrictToSubspace_apply_coe (M N : Submodule 𝕜 H) {T : FiniteRankOp 𝕜 H}
    (hrng : T.range ≤ N) (m : M) :
    (restrictToSubspace M N hrng m : H) = T.toOp m.1 := rfl

end SubspaceRestrict

section ObjectsAndHomSets

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The principal left ideal object $\mathcal{S} P_M \in \mathbf{v}\mathscr{L}(\mathcal{S})$
associated to a finite-dimensional subspace $M \le H$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftIdealObj (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    LeftIdealCat (FiniteRankOp 𝕜 H) :=
  LeftIdealCat.mkObj (isIdempotentElem_projOp M)

omit [CompleteSpace H] in
/-- The underlying carrier of `leftIdealObj M` is the principal left ideal generated by
`projOp M`. -/
theorem leftIdealObj_carrier (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (leftIdealObj M).carrier = leftPrincipalIdeal (projOp M) :=
  rfl

/-- The principal right ideal object $P_M \mathcal{S} \in \mathbf{v}\mathscr{R}(\mathcal{S})$
associated to a finite-dimensional subspace $M \le H$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rightIdealObj (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    RightIdealCat (FiniteRankOp 𝕜 H) :=
  RightIdealCat.mkObj (isIdempotentElem_projOp M)

/-- **Lemma 3.2(1)**: Every object of $\mathscr{L}(\mathcal{S})$ has the form $\mathcal{S} P_M$
for a finite-dimensional subspace $M \le H$. -/
theorem exists_leftIdealObj (I : LeftIdealCat (FiniteRankOp 𝕜 H)) :
    ∃ (M : Submodule 𝕜 H) (_ : FiniteDimensional 𝕜 M), I = leftIdealObj M := by
  obtain ⟨e, he, rfl⟩ := I.exists_mkObj
  obtain ⟨M, hM, hL⟩ := exists_projOp_greenL e
  exact ⟨M, hM, (LeftIdealCat.mkObj_eq_mkObj_iff he (isIdempotentElem_projOp M)).mpr hL⟩

/-- **Lemma 3.2(2)**: $\mathcal{S} P_M = \{T \in \mathcal{S} : R(T) \subseteq M\}$. -/
theorem mem_leftIdealObj_iff (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M]
    (T : FiniteRankOp 𝕜 H) :
    T ∈ (leftIdealObj M).carrier ↔ T.range ≤ M := by
  change T ∈ leftPrincipalIdeal (projOp M) ↔ T.range ≤ M
  rw [mem_leftPrincipalIdeal_iff, greenLLE_iff_leftPrincipalIdeal_subset,
    leftPrincipalIdeal_subset_iff, projOp_range]

/-- **Lemma 3.3(1)**: Every object of $\mathscr{R}(\mathcal{S})$ has the form $P_M \mathcal{S}$
for a finite-dimensional subspace $M \le H$. -/
theorem exists_rightIdealObj (I : RightIdealCat (FiniteRankOp 𝕜 H)) :
    ∃ (M : Submodule 𝕜 H) (_ : FiniteDimensional 𝕜 M), I = rightIdealObj M := by
  obtain ⟨e, he, rfl⟩ := I.exists_mkObj
  obtain ⟨M, hM, hR⟩ := exists_projOp_greenR e
  exact ⟨M, hM, (RightIdealCat.mkObj_eq_mkObj_iff he (isIdempotentElem_projOp M)).mpr hR⟩

/-- **Lemma 3.3(2)**: $P_M \mathcal{S} = \{T \in \mathcal{S} : M^\perp \subseteq Z(T)\}$. -/
theorem mem_rightIdealObj_iff (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M]
    (T : FiniteRankOp 𝕜 H) :
    T ∈ (rightIdealObj M).carrier ↔ Mᗮ ≤ T.ker := by
  change T ∈ rightPrincipalIdeal (projOp M) ↔ Mᗮ ≤ T.ker
  rw [mem_rightPrincipalIdeal_iff, greenRLE_iff_rightPrincipalIdeal_subset,
    rightPrincipalIdeal_subset_iff, projOp_ker]

/-- The subspace $P_M \mathcal{S} P_N = \{T \in \mathcal{S} : M^\perp \subseteq Z(T) \land
R(T) \subseteq N\}$ of operators representing morphisms $\mathcal{S} P_M \to \mathcal{S} P_N$
(and $P_N \mathcal{S} \to P_M \mathcal{S}$). -/
@[expose, nolint defsWithUnderscore]
def SubspaceHomOp (M N : Submodule 𝕜 H) : Submodule 𝕜 (FiniteRankOp 𝕜 H) where
  carrier := {T : FiniteRankOp 𝕜 H | Mᗮ ≤ T.ker ∧ T.range ≤ N}
  zero_mem' := ⟨fun _ _ ↦ rfl, by rintro _ ⟨_, rfl⟩; exact N.zero_mem⟩
  add_mem' {A B} hA hB :=
    ⟨fun x hx ↦ by
      have hAx : A.toOp x = 0 := hA.1 hx
      have hBx : B.toOp x = 0 := hB.1 hx
      change A.toOp x + B.toOp x = 0
      rw [hAx, hBx, add_zero],
     by
      rintro _ ⟨x, rfl⟩
      exact N.add_mem (hA.2 ⟨x, rfl⟩) (hB.2 ⟨x, rfl⟩)⟩
  smul_mem' c {A} hA :=
    ⟨fun x hx ↦ by
      have hAx : A.toOp x = 0 := hA.1 hx
      change c • A.toOp x = 0
      rw [hAx, smul_zero],
     by
      rintro _ ⟨x, rfl⟩
      exact N.smul_mem c (hA.2 ⟨x, rfl⟩)⟩

omit [CompleteSpace H] in
@[simp, grind =]
theorem mem_subspaceHomOp_iff {M N : Submodule 𝕜 H} {T : FiniteRankOp 𝕜 H} :
    T ∈ SubspaceHomOp M N ↔ Mᗮ ≤ T.ker ∧ T.range ≤ N :=
  Iff.rfl

omit [CompleteSpace H] in
theorem SubspaceHomOp.projOp_mul_mul_projOp {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] {T : FiniteRankOp 𝕜 H}
    (hT : T ∈ SubspaceHomOp M N) :
    projOp M * T * projOp N = T :=
  (exists_idem_mul_mul_idem_iff (isIdempotentElem_projOp M) (isIdempotentElem_projOp N)).mp
    ((mem_sandwich_projOp_iff T).mpr hT)

/-- **Lemma 3.2(3)**: Canonical bijection
$P_M \mathcal{S} P_N \simeq \mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N)$ sending
$T \mapsto \rho(P_M, T, P_N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftIdealHomEquiv (M N : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    SubspaceHomOp M N ≃ (leftIdealObj M ⟶ leftIdealObj N) where
  toFun T :=
    LeftIdealCat.rMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
      (SubspaceHomOp.projOp_mul_mul_projOp T.2)
  invFun φ :=
    ⟨LeftIdealCat.homVal (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) φ,
      (mem_sandwich_projOp_iff _).mp
        ((exists_idem_mul_mul_idem_iff (isIdempotentElem_projOp M)
          (isIdempotentElem_projOp N)).mpr (LeftIdealCat.homVal_spec _ _ φ))⟩
  left_inv T := Subtype.ext
    (LeftIdealCat.homVal_rMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
      (SubspaceHomOp.projOp_mul_mul_projOp T.2))
  right_inv φ := LeftIdealCat.rMor_homVal _ _ φ

omit [CompleteSpace H] in
@[simp, grind =]
theorem leftIdealHomEquiv_apply_toFun_coe {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp M N) (x : (leftIdealObj M).carrier) :
    ((leftIdealHomEquiv M N T).toFun x).1 = x.1 * T.1 :=
  LeftIdealCat.rMor_toFun_coe (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
    (SubspaceHomOp.projOp_mul_mul_projOp T.2) x

omit [CompleteSpace H] in
@[simp, grind =]
theorem leftIdealHomEquiv_symm_apply_coe {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (φ : leftIdealObj M ⟶ leftIdealObj N) :
    ((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H) =
      LeftIdealCat.homVal (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) φ := rfl

/-- **Lemma 3.3(3)**: Canonical bijection
$P_N \mathcal{S} P_M \simeq \mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S})$ sending
$T \mapsto \lambda(P_M, T, P_N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rightIdealHomEquiv (M N : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    SubspaceHomOp N M ≃ (rightIdealObj M ⟶ rightIdealObj N) where
  toFun T :=
    RightIdealCat.lMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
      (SubspaceHomOp.projOp_mul_mul_projOp T.2)
  invFun ψ :=
    ⟨RightIdealCat.homVal (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) ψ,
      (mem_sandwich_projOp_iff _).mp
        ((exists_idem_mul_mul_idem_iff (isIdempotentElem_projOp N)
          (isIdempotentElem_projOp M)).mpr (RightIdealCat.homVal_spec _ _ ψ))⟩
  left_inv T := Subtype.ext
    (RightIdealCat.homVal_lMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
      (SubspaceHomOp.projOp_mul_mul_projOp T.2))
  right_inv ψ := RightIdealCat.lMor_homVal _ _ ψ

omit [CompleteSpace H] in
@[simp, grind =]
theorem rightIdealHomEquiv_apply_toFun_coe {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp N M) (x : (rightIdealObj M).carrier) :
    ((rightIdealHomEquiv M N T).toFun x).1 = T.1 * x.1 :=
  RightIdealCat.lMor_toFun_coe (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
    (SubspaceHomOp.projOp_mul_mul_projOp T.2) x

omit [CompleteSpace H] in
@[simp, grind =]
theorem rightIdealHomEquiv_symm_apply_coe {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (ψ : rightIdealObj M ⟶ rightIdealObj N) :
    ((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H) =
      RightIdealCat.homVal (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) ψ := rfl

end ObjectsAndHomSets

section NormedHomSpaces

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

section LeftIdealNormed

variable {M N : Submodule 𝕜 H} [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]

noncomputable instance instZeroLeftIdealHom : Zero (leftIdealObj M ⟶ leftIdealObj N) where
  zero := leftIdealHomEquiv M N 0
noncomputable instance instAddLeftIdealHom : Add (leftIdealObj M ⟶ leftIdealObj N) where
  add φ₁ φ₂ := leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₁ +
    (leftIdealHomEquiv M N).symm φ₂)
noncomputable instance instNegLeftIdealHom : Neg (leftIdealObj M ⟶ leftIdealObj N) where
  neg φ := leftIdealHomEquiv M N (-((leftIdealHomEquiv M N).symm φ))
noncomputable instance instSubLeftIdealHom : Sub (leftIdealObj M ⟶ leftIdealObj N) where
  sub φ₁ φ₂ := leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₁ -
    (leftIdealHomEquiv M N).symm φ₂)
noncomputable instance instNSMulLeftIdealHom : SMul ℕ (leftIdealObj M ⟶ leftIdealObj N) where
  smul n φ := leftIdealHomEquiv M N (n • (leftIdealHomEquiv M N).symm φ)
noncomputable instance instZSMulLeftIdealHom : SMul ℤ (leftIdealObj M ⟶ leftIdealObj N) where
  smul n φ := leftIdealHomEquiv M N (n • (leftIdealHomEquiv M N).symm φ)
noncomputable instance instSMulLeftIdealHom : SMul 𝕜 (leftIdealObj M ⟶ leftIdealObj N) where
  smul c φ := leftIdealHomEquiv M N (c • (leftIdealHomEquiv M N).symm φ)
noncomputable instance instNormLeftIdealHom : Norm (leftIdealObj M ⟶ leftIdealObj N) where
  norm φ := ‖((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H)‖

omit [CompleteSpace H] in
theorem zero_leftIdealHom :
    (0 : leftIdealObj M ⟶ leftIdealObj N) = leftIdealHomEquiv M N 0 := rfl

omit [CompleteSpace H] in
theorem add_leftIdealHom (φ₁ φ₂ : leftIdealObj M ⟶ leftIdealObj N) :
    φ₁ + φ₂ = leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₁ +
      (leftIdealHomEquiv M N).symm φ₂) := rfl

omit [CompleteSpace H] in
theorem neg_leftIdealHom (φ : leftIdealObj M ⟶ leftIdealObj N) :
    -φ = leftIdealHomEquiv M N (-((leftIdealHomEquiv M N).symm φ)) := rfl

omit [CompleteSpace H] in
theorem sub_leftIdealHom (φ₁ φ₂ : leftIdealObj M ⟶ leftIdealObj N) :
    φ₁ - φ₂ = leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₁ -
      (leftIdealHomEquiv M N).symm φ₂) := rfl

omit [CompleteSpace H] in
theorem smul_leftIdealHom (c : 𝕜) (φ : leftIdealObj M ⟶ leftIdealObj N) :
    c • φ = leftIdealHomEquiv M N (c • (leftIdealHomEquiv M N).symm φ) := rfl

omit [CompleteSpace H] in
theorem leftIdealHom_norm_def (φ : leftIdealObj M ⟶ leftIdealObj N) :
    ‖φ‖ = ‖((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H)‖ := rfl

noncomputable instance instAddCommGroupLeftIdealHom :
    AddCommGroup (leftIdealObj M ⟶ leftIdealObj N) :=
  (leftIdealHomEquiv M N).symm.injective.addCommGroup
    (leftIdealHomEquiv M N).symm
    ((leftIdealHomEquiv M N).symm_apply_apply 0)
    (fun _φ₁ _φ₂ ↦ (leftIdealHomEquiv M N).symm_apply_apply _)
    (fun _φ ↦ (leftIdealHomEquiv M N).symm_apply_apply _)
    (fun _φ₁ _φ₂ ↦ (leftIdealHomEquiv M N).symm_apply_apply _)
    (fun φ n ↦ (leftIdealHomEquiv M N).symm_apply_apply (n • (leftIdealHomEquiv M N).symm φ))
    (fun φ n ↦ (leftIdealHomEquiv M N).symm_apply_apply (n • (leftIdealHomEquiv M N).symm φ))

noncomputable instance instModuleLeftIdealHom :
    Module 𝕜 (leftIdealObj M ⟶ leftIdealObj N) :=
  (leftIdealHomEquiv M N).symm.injective.module 𝕜
    { toFun := (leftIdealHomEquiv M N).symm
      map_zero' := (leftIdealHomEquiv M N).symm_apply_apply 0
      map_add' := fun _φ₁ _φ₂ ↦ (leftIdealHomEquiv M N).symm_apply_apply _ }
    (fun c φ ↦ (leftIdealHomEquiv M N).symm_apply_apply (c • (leftIdealHomEquiv M N).symm φ))

/-- The $\mathbf{K}$-linear equivalence between morphisms $\mathcal{S} P_M \to \mathcal{S} P_N$
in $\mathscr{L}(\mathcal{S})$ and finite-rank operators $U \in \mathcal{S}$ with
$\ker(U) \supseteq M^\perp$ and $\mathrm{ran}(U) \subseteq N$. -/
@[expose, nolint defsWithUnderscore] noncomputable def leftIdealHomLinearEquiv :
    (leftIdealObj M ⟶ leftIdealObj N) ≃ₗ[𝕜] SubspaceHomOp M N where
  toEquiv := (leftIdealHomEquiv M N).symm
  map_add' _φ₁ _φ₂ := (leftIdealHomEquiv M N).symm_apply_apply _
  map_smul' _c _φ := (leftIdealHomEquiv M N).symm_apply_apply _

omit [CompleteSpace H] in
theorem leftIdealHom_add_toFun_coe (φ₁ φ₂ : leftIdealObj M ⟶ leftIdealObj N)
    (x : (leftIdealObj M).carrier) :
    ((φ₁ + φ₂).toFun x).1 = (φ₁.toFun x).1 + (φ₂.toFun x).1 := by
  have h1 : leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₁) = φ₁ :=
    (leftIdealHomEquiv M N).apply_symm_apply φ₁
  have h2 : leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ₂) = φ₂ :=
    (leftIdealHomEquiv M N).apply_symm_apply φ₂
  rw [add_leftIdealHom, leftIdealHomEquiv_apply_toFun_coe]
  change x.1 * (((leftIdealHomEquiv M N).symm φ₁ : FiniteRankOp 𝕜 H) +
    ((leftIdealHomEquiv M N).symm φ₂ : FiniteRankOp 𝕜 H)) = _
  rw [mul_add, ← leftIdealHomEquiv_apply_toFun_coe, ← leftIdealHomEquiv_apply_toFun_coe, h1, h2]

omit [CompleteSpace H] in
theorem leftIdealHom_smul_toFun_coe (c : 𝕜) (φ : leftIdealObj M ⟶ leftIdealObj N)
    (x : (leftIdealObj M).carrier) :
    ((c • φ).toFun x).1 = c • (φ.toFun x).1 := by
  have h1 : leftIdealHomEquiv M N ((leftIdealHomEquiv M N).symm φ) = φ :=
    (leftIdealHomEquiv M N).apply_symm_apply φ
  rw [smul_leftIdealHom, leftIdealHomEquiv_apply_toFun_coe]
  change x.1 * (c • ((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H)) = _
  have hsmul : x.1 * (c • ((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H)) =
      c • (x.1 * ((leftIdealHomEquiv M N).symm φ : FiniteRankOp 𝕜 H)) := by
    apply FiniteRankOp.ext
    ext v
    simp
  rw [hsmul, ← leftIdealHomEquiv_apply_toFun_coe, h1]

/-- **Proposition 3.1**: Each hom-set $\mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N)$
is a normed space with $\lVert \rho(P_M, T, P_N) \rVert = \lVert T \rVert$. -/
noncomputable instance instNormedAddCommGroupLeftIdealHom :
    NormedAddCommGroup (leftIdealObj M ⟶ leftIdealObj N) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖(leftIdealHomLinearEquiv φ : FiniteRankOp 𝕜 H)‖
      map_zero' := by rw [map_zero]; exact norm_zero
      add_le' := fun φ₁ φ₂ ↦ by rw [map_add]; exact norm_add_le _ _
      neg' := fun φ ↦ by rw [map_neg]; exact norm_neg _
      eq_zero_of_map_eq_zero' := fun φ h ↦
        leftIdealHomLinearEquiv.injective
          (by rw [map_zero]; exact Subtype.ext (norm_eq_zero.mp h)) }

noncomputable instance instNormedSpaceLeftIdealHom :
    NormedSpace 𝕜 (leftIdealObj M ⟶ leftIdealObj N) where
  norm_smul_le c φ := by
    change ‖(leftIdealHomLinearEquiv (c • φ) : FiniteRankOp 𝕜 H)‖ ≤
      ‖c‖ * ‖(leftIdealHomLinearEquiv φ : FiniteRankOp 𝕜 H)‖
    rw [map_smul]
    exact norm_smul_le c _

/-- `leftIdealHomEquiv M N` is a `𝕜`-linear isometric equivalence between $P_M \mathcal{S} P_N$
and $\mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N)$. -/
noncomputable def leftIdealHomLinearIsometryEquiv :
    SubspaceHomOp M N ≃ₗᵢ[𝕜] (leftIdealObj M ⟶ leftIdealObj N) where
  toLinearEquiv := leftIdealHomLinearEquiv.symm
  norm_map' T := by
    change ‖(leftIdealHomLinearEquiv (leftIdealHomLinearEquiv.symm T) : FiniteRankOp 𝕜 H)‖ = ‖T‖
    rw [LinearEquiv.apply_symm_apply]
    rfl

attribute [nolint defsWithUnderscore] instZeroLeftIdealHom instAddLeftIdealHom
  instNegLeftIdealHom instSubLeftIdealHom instNSMulLeftIdealHom instZSMulLeftIdealHom
  instSMulLeftIdealHom instNormLeftIdealHom instAddCommGroupLeftIdealHom instModuleLeftIdealHom
  instNormedAddCommGroupLeftIdealHom instNormedSpaceLeftIdealHom leftIdealHomLinearIsometryEquiv

omit [CompleteSpace H] in
/-- The norm $\lVert \rho(P_M, T, P_N) \rVert = \lVert T \rVert$ coincides with the operator norm
of $\rho(P_M, T, P_N) : \mathcal{S} P_M \to \mathcal{S} P_N$. -/
theorem opNorm_leftIdealHom_eq (φ : leftIdealObj M ⟶ leftIdealObj N) :
    (∀ x : (leftIdealObj M).carrier, ‖(φ.toFun x).1‖ ≤ ‖φ‖ * ‖x.1‖) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ x : (leftIdealObj M).carrier, ‖(φ.toFun x).1‖ ≤ C * ‖x.1‖) →
        ‖φ‖ ≤ C) := by
  set T : SubspaceHomOp M N := (leftIdealHomEquiv M N).symm φ
  have hφ_eq : leftIdealHomEquiv M N T = φ := (leftIdealHomEquiv M N).apply_symm_apply φ
  have hnorm_φ : ‖φ‖ = ‖T.1‖ := rfl
  refine ⟨fun x ↦ ?_, fun C hC hbound ↦ ?_⟩
  · have hval : (φ.toFun x).1 = x.1 * T.1 := by
      rw [← hφ_eq, leftIdealHomEquiv_apply_toFun_coe]
    rw [hval, hnorm_φ, mul_comm]
    exact norm_mul_le x.1 T.1
  · by_cases hM : M = ⊥
    · subst hM
      have hT0 : T.1 = 0 := by
        apply FiniteRankOp.ext
        ext v
        exact T.2.1 (by simp)
      rw [hnorm_φ, hT0, norm_zero]
      exact hC
    · let pM : (leftIdealObj M).carrier :=
        ⟨projOp M, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl _)⟩
      have hpM_norm : ‖pM.1‖ = 1 := norm_projOp_of_ne_bot hM
      have hval : (φ.toFun pM).1 = T.1 := by
        have h1 : (φ.toFun pM).1 = projOp M * T.1 := by
          rw [← hφ_eq, leftIdealHomEquiv_apply_toFun_coe]
        rw [h1, (projOp_mul_eq_self_iff T.1).mpr T.2.1]
      have hb := hbound pM
      rw [hval, hpM_norm, mul_one] at hb
      rwa [hnorm_φ]

end LeftIdealNormed

section RightIdealNormed

variable {M N : Submodule 𝕜 H} [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]

noncomputable instance instZeroRightIdealHom : Zero (rightIdealObj M ⟶ rightIdealObj N) where
  zero := rightIdealHomEquiv M N 0
noncomputable instance instAddRightIdealHom : Add (rightIdealObj M ⟶ rightIdealObj N) where
  add ψ₁ ψ₂ := rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₁ +
    (rightIdealHomEquiv M N).symm ψ₂)
noncomputable instance instNegRightIdealHom : Neg (rightIdealObj M ⟶ rightIdealObj N) where
  neg ψ := rightIdealHomEquiv M N (-((rightIdealHomEquiv M N).symm ψ))
noncomputable instance instSubRightIdealHom : Sub (rightIdealObj M ⟶ rightIdealObj N) where
  sub ψ₁ ψ₂ := rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₁ -
    (rightIdealHomEquiv M N).symm ψ₂)
noncomputable instance instNSMulRightIdealHom : SMul ℕ (rightIdealObj M ⟶ rightIdealObj N) where
  smul n ψ := rightIdealHomEquiv M N (n • (rightIdealHomEquiv M N).symm ψ)
noncomputable instance instZSMulRightIdealHom : SMul ℤ (rightIdealObj M ⟶ rightIdealObj N) where
  smul n ψ := rightIdealHomEquiv M N (n • (rightIdealHomEquiv M N).symm ψ)
noncomputable instance instSMulRightIdealHom : SMul 𝕜 (rightIdealObj M ⟶ rightIdealObj N) where
  smul c ψ := rightIdealHomEquiv M N (c • (rightIdealHomEquiv M N).symm ψ)
noncomputable instance instNormRightIdealHom : Norm (rightIdealObj M ⟶ rightIdealObj N) where
  norm ψ := ‖((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H)‖

omit [CompleteSpace H] in
theorem zero_rightIdealHom :
    (0 : rightIdealObj M ⟶ rightIdealObj N) = rightIdealHomEquiv M N 0 := rfl

omit [CompleteSpace H] in
theorem add_rightIdealHom (ψ₁ ψ₂ : rightIdealObj M ⟶ rightIdealObj N) :
    ψ₁ + ψ₂ = rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₁ +
      (rightIdealHomEquiv M N).symm ψ₂) := rfl

omit [CompleteSpace H] in
theorem neg_rightIdealHom (ψ : rightIdealObj M ⟶ rightIdealObj N) :
    -ψ = rightIdealHomEquiv M N (-((rightIdealHomEquiv M N).symm ψ)) := rfl

omit [CompleteSpace H] in
theorem sub_rightIdealHom (ψ₁ ψ₂ : rightIdealObj M ⟶ rightIdealObj N) :
    ψ₁ - ψ₂ = rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₁ -
      (rightIdealHomEquiv M N).symm ψ₂) := rfl

omit [CompleteSpace H] in
theorem smul_rightIdealHom (c : 𝕜) (ψ : rightIdealObj M ⟶ rightIdealObj N) :
    c • ψ = rightIdealHomEquiv M N (c • (rightIdealHomEquiv M N).symm ψ) := rfl

omit [CompleteSpace H] in
theorem rightIdealHom_norm_def (ψ : rightIdealObj M ⟶ rightIdealObj N) :
    ‖ψ‖ = ‖((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H)‖ := rfl

noncomputable instance instAddCommGroupRightIdealHom :
    AddCommGroup (rightIdealObj M ⟶ rightIdealObj N) :=
  (rightIdealHomEquiv M N).symm.injective.addCommGroup
    (rightIdealHomEquiv M N).symm
    ((rightIdealHomEquiv M N).symm_apply_apply 0)
    (fun _ψ₁ _ψ₂ ↦ (rightIdealHomEquiv M N).symm_apply_apply _)
    (fun _ψ ↦ (rightIdealHomEquiv M N).symm_apply_apply _)
    (fun _ψ₁ _ψ₂ ↦ (rightIdealHomEquiv M N).symm_apply_apply _)
    (fun ψ n ↦ (rightIdealHomEquiv M N).symm_apply_apply (n • (rightIdealHomEquiv M N).symm ψ))
    (fun ψ n ↦ (rightIdealHomEquiv M N).symm_apply_apply (n • (rightIdealHomEquiv M N).symm ψ))

noncomputable instance instModuleRightIdealHom :
    Module 𝕜 (rightIdealObj M ⟶ rightIdealObj N) :=
  (rightIdealHomEquiv M N).symm.injective.module 𝕜
    { toFun := (rightIdealHomEquiv M N).symm
      map_zero' := (rightIdealHomEquiv M N).symm_apply_apply 0
      map_add' := fun _ψ₁ _ψ₂ ↦ (rightIdealHomEquiv M N).symm_apply_apply _ }
    (fun c ψ ↦ (rightIdealHomEquiv M N).symm_apply_apply (c • (rightIdealHomEquiv M N).symm ψ))

/-- The $\mathbf{K}$-linear equivalence between morphisms $P_M \mathcal{S} \to P_N \mathcal{S}$
in $\mathscr{R}(\mathcal{S})$ and finite-rank operators $V \in \mathcal{S}$ with
$\ker(V) \supseteq N^\perp$ and $\mathrm{ran}(V) \subseteq M$. -/
@[expose, nolint defsWithUnderscore] noncomputable def rightIdealHomLinearEquiv :
    (rightIdealObj M ⟶ rightIdealObj N) ≃ₗ[𝕜] SubspaceHomOp N M where
  toEquiv := (rightIdealHomEquiv M N).symm
  map_add' _ψ₁ _ψ₂ := (rightIdealHomEquiv M N).symm_apply_apply _
  map_smul' _c _ψ := (rightIdealHomEquiv M N).symm_apply_apply _

omit [CompleteSpace H] in
theorem rightIdealHom_add_toFun_coe (ψ₁ ψ₂ : rightIdealObj M ⟶ rightIdealObj N)
    (x : (rightIdealObj M).carrier) :
    ((ψ₁ + ψ₂).toFun x).1 = (ψ₁.toFun x).1 + (ψ₂.toFun x).1 := by
  have h1 : rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₁) = ψ₁ :=
    (rightIdealHomEquiv M N).apply_symm_apply ψ₁
  have h2 : rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ₂) = ψ₂ :=
    (rightIdealHomEquiv M N).apply_symm_apply ψ₂
  rw [add_rightIdealHom, rightIdealHomEquiv_apply_toFun_coe]
  change (((rightIdealHomEquiv M N).symm ψ₁ : FiniteRankOp 𝕜 H) +
    ((rightIdealHomEquiv M N).symm ψ₂ : FiniteRankOp 𝕜 H)) * x.1 = _
  rw [add_mul, ← rightIdealHomEquiv_apply_toFun_coe, ← rightIdealHomEquiv_apply_toFun_coe, h1, h2]

omit [CompleteSpace H] in
theorem rightIdealHom_smul_toFun_coe (c : 𝕜) (ψ : rightIdealObj M ⟶ rightIdealObj N)
    (x : (rightIdealObj M).carrier) :
    ((c • ψ).toFun x).1 = c • (ψ.toFun x).1 := by
  have h1 : rightIdealHomEquiv M N ((rightIdealHomEquiv M N).symm ψ) = ψ :=
    (rightIdealHomEquiv M N).apply_symm_apply ψ
  rw [smul_rightIdealHom, rightIdealHomEquiv_apply_toFun_coe]
  change (c • ((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H)) * x.1 = _
  have hsmul : (c • ((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H)) * x.1 =
      c • (((rightIdealHomEquiv M N).symm ψ : FiniteRankOp 𝕜 H) * x.1) := by
    apply FiniteRankOp.ext
    ext v
    simp
  rw [hsmul, ← rightIdealHomEquiv_apply_toFun_coe, h1]

/-- **Proposition 3.2**: Each hom-set $\mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S})$
is a normed space with $\lVert \lambda(P_M, T, P_N) \rVert = \lVert T \rVert$. -/
noncomputable instance instNormedAddCommGroupRightIdealHom :
    NormedAddCommGroup (rightIdealObj M ⟶ rightIdealObj N) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun ψ ↦ ‖(rightIdealHomLinearEquiv ψ : FiniteRankOp 𝕜 H)‖
      map_zero' := by rw [map_zero]; exact norm_zero
      add_le' := fun ψ₁ ψ₂ ↦ by rw [map_add]; exact norm_add_le _ _
      neg' := fun ψ ↦ by rw [map_neg]; exact norm_neg _
      eq_zero_of_map_eq_zero' := fun ψ h ↦
        rightIdealHomLinearEquiv.injective
          (by rw [map_zero]; exact Subtype.ext (norm_eq_zero.mp h)) }

noncomputable instance instNormedSpaceRightIdealHom :
    NormedSpace 𝕜 (rightIdealObj M ⟶ rightIdealObj N) where
  norm_smul_le c ψ := by
    change ‖(rightIdealHomLinearEquiv (c • ψ) : FiniteRankOp 𝕜 H)‖ ≤
      ‖c‖ * ‖(rightIdealHomLinearEquiv ψ : FiniteRankOp 𝕜 H)‖
    rw [map_smul]
    exact norm_smul_le c _

/-- `rightIdealHomEquiv M N` is a `𝕜`-linear isometric equivalence between $P_N \mathcal{S} P_M$
and $\mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S})$. -/
noncomputable def rightIdealHomLinearIsometryEquiv :
    SubspaceHomOp N M ≃ₗᵢ[𝕜] (rightIdealObj M ⟶ rightIdealObj N) where
  toLinearEquiv := rightIdealHomLinearEquiv.symm
  norm_map' T := by
    change ‖(rightIdealHomLinearEquiv (rightIdealHomLinearEquiv.symm T) : FiniteRankOp 𝕜 H)‖ = ‖T‖
    rw [LinearEquiv.apply_symm_apply]
    rfl

attribute [nolint defsWithUnderscore] instZeroRightIdealHom instAddRightIdealHom
  instNegRightIdealHom instSubRightIdealHom instNSMulRightIdealHom instZSMulRightIdealHom
  instSMulRightIdealHom instNormRightIdealHom instAddCommGroupRightIdealHom
  instModuleRightIdealHom instNormedAddCommGroupRightIdealHom instNormedSpaceRightIdealHom
  rightIdealHomLinearIsometryEquiv

omit [CompleteSpace H] in
/-- The norm $\lVert \lambda(P_M, T, P_N) \rVert = \lVert T \rVert$ coincides with the operator norm
of $\lambda(P_M, T, P_N) : P_M \mathcal{S} \to P_N \mathcal{S}$. -/
theorem opNorm_rightIdealHom_eq (ψ : rightIdealObj M ⟶ rightIdealObj N) :
    (∀ x : (rightIdealObj M).carrier, ‖(ψ.toFun x).1‖ ≤ ‖ψ‖ * ‖x.1‖) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ x : (rightIdealObj M).carrier, ‖(ψ.toFun x).1‖ ≤ C * ‖x.1‖) →
        ‖ψ‖ ≤ C) := by
  set T : SubspaceHomOp N M := (rightIdealHomEquiv M N).symm ψ
  have hψ_eq : rightIdealHomEquiv M N T = ψ := (rightIdealHomEquiv M N).apply_symm_apply ψ
  have hnorm_ψ : ‖ψ‖ = ‖T.1‖ := rfl
  refine ⟨fun x ↦ ?_, fun C hC hbound ↦ ?_⟩
  · have hval : (ψ.toFun x).1 = T.1 * x.1 := by
      rw [← hψ_eq, rightIdealHomEquiv_apply_toFun_coe]
    rw [hval, hnorm_ψ]
    exact norm_mul_le T.1 x.1
  · by_cases hM : M = ⊥
    · subst hM
      have hT0 : T.1 = 0 := by
        apply FiniteRankOp.ext
        ext v
        have hv : T.1.toOp v ∈ (⊥ : Submodule 𝕜 H) := T.2.2 ⟨v, rfl⟩
        exact hv
      rw [hnorm_ψ, hT0, norm_zero]
      exact hC
    · let pM : (rightIdealObj M).carrier :=
        ⟨projOp M, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl _)⟩
      have hpM_norm : ‖pM.1‖ = 1 := norm_projOp_of_ne_bot hM
      have hval : (ψ.toFun pM).1 = T.1 := by
        have h1 : (ψ.toFun pM).1 = T.1 * projOp M := by
          rw [← hψ_eq, rightIdealHomEquiv_apply_toFun_coe]
        rw [h1, (mul_projOp_eq_self_iff T.1).mpr T.2.2]
      have hb := hbound pM
      rw [hval, hpM_norm, mul_one] at hb
      rwa [hnorm_ψ]

end RightIdealNormed

end NormedHomSpaces

section RetractionsAndFactorizations

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Inclusion preorder on $\mathscr{L}(\mathcal{S})$:
$\mathcal{S} P_M \subseteq \mathcal{S} P_N \iff M \subseteq N$. -/
theorem leftIdeal_subLE_iff {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    subLE (leftIdealObj M) (leftIdealObj N) ↔ M ≤ N := by
  change leftPrincipalIdeal (projOp M) ⊆ leftPrincipalIdeal (projOp N) ↔ M ≤ N
  rw [leftPrincipalIdeal_subset_iff, projOp_range, projOp_range]

/-- **Proposition 3.5(1)**: Inclusion preorder on $\mathscr{R}(\mathcal{S})$:
$P_M \mathcal{S} \subseteq P_N \mathcal{S} \iff M \subseteq N$. -/
theorem rightIdeal_subLE_iff {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    subLE (rightIdealObj M) (rightIdealObj N) ↔ M ≤ N := by
  change rightPrincipalIdeal (projOp M) ⊆ rightPrincipalIdeal (projOp N) ↔ M ≤ N
  rw [rightPrincipalIdeal_subset_iff, projOp_ker, projOp_ker,
    Submodule.orthogonal_le_orthogonal_iff]

/-- Canonical retraction $\rho(P_N, P_M, P_M) : \mathcal{S} P_N \to \mathcal{S} P_M$ for
$M \le N$. -/
@[expose, nolint defsWithUnderscore] noncomputable def leftIdealRetraction {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    leftIdealObj N ⟶ leftIdealObj M :=
  leftIdealHomEquiv N M
    ⟨projOp M, by rw [projOp_ker]; exact Submodule.orthogonal_le hMN, by rw [projOp_range]⟩

/-- Canonical retraction $\lambda(P_N, P_M, P_M) : P_N \mathcal{S} \to P_M \mathcal{S}$ for
$M \le N$. -/
@[expose, nolint defsWithUnderscore] noncomputable def rightIdealRetraction {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    rightIdealObj N ⟶ rightIdealObj M :=
  rightIdealHomEquiv N M
    ⟨projOp M, by rw [projOp_ker], by rw [projOp_range]; exact hMN⟩

omit [CompleteSpace H] in
/-- Core Hilbert-space rigidity lemma: any contractive operator $T \in \mathcal{S}$
($\lVert T \rVert \le 1$) with $R(T) \subseteq M$ acting as the identity on $M$ must equal the
orthogonal projection $P_M$. -/
private theorem eq_projOp_of_norm_le_one_of_range_le {M : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] {T : FiniteRankOp 𝕜 H}
    (hnorm : ‖T‖ ≤ 1) (hrng : T.range ≤ M) (hfix : ∀ m ∈ M, T.toOp m = m) :
    T = projOp M := by
  have horth_zero : ∀ u ∈ Mᗮ, T.toOp u = 0 := by
    intro u hu
    by_contra hTu
    have hTu_mem : T.toOp u ∈ M := hrng ⟨u, rfl⟩
    have horth_inner : inner 𝕜 (T.toOp u) u = 0 := (Submodule.mem_orthogonal M u).mp hu _ hTu_mem
    have hTu_norm_pos : 0 < ‖T.toOp u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTu)
    obtain ⟨n, hn⟩ := exists_nat_gt (‖u‖ ^ 2 / ‖T.toOp u‖ ^ 2)
    let c : 𝕜 := (n : 𝕜)
    have hT_vec : T.toOp (c • T.toOp u + u) = (c + 1) • T.toOp u := by
      rw [map_add, map_smul, hfix (T.toOp u) hTu_mem, add_smul, one_smul]
    have hnorm_lhs : ‖T.toOp (c • T.toOp u + u)‖ ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖T.toOp u‖ ^ 2 := by
      rw [hT_vec, norm_smul, mul_pow]
      have hc1 : ‖c + 1‖ = (n : ℝ) + 1 := by
        have hcast : c + 1 = (((n : ℝ) + 1 : ℝ) : 𝕜) := by simp [c]
        rw [hcast, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      rw [hc1]
    have hnorm_rhs : ‖c • T.toOp u + u‖ ^ 2 = (n : ℝ) ^ 2 * ‖T.toOp u‖ ^ 2 + ‖u‖ ^ 2 := by
      have horth_scaled : inner 𝕜 (c • T.toOp u) u = 0 := by
        rw [inner_smul_left, horth_inner, mul_zero]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • T.toOp u) u horth_scaled,
        ← sq, ← sq, norm_smul, mul_pow]
      have hc0 : ‖c‖ = (n : ℝ) := by
        have hcast : c = ((n : ℝ) : 𝕜) := by simp [c]
        rw [hcast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [hc0]
    have hle_op : ‖T.toOp (c • T.toOp u + u)‖ ≤ ‖c • T.toOp u + u‖ := by
      calc ‖T.toOp (c • T.toOp u + u)‖
          ≤ ‖T.toOp‖ * ‖c • T.toOp u + u‖ := T.toOp.le_opNorm _
        _ ≤ 1 * ‖c • T.toOp u + u‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖c • T.toOp u + u‖ := one_mul _
    have hsq : ((n : ℝ) + 1) ^ 2 * ‖T.toOp u‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖T.toOp u‖ ^ 2 + ‖u‖ ^ 2 := by
      rw [← hnorm_lhs, ← hnorm_rhs]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
    have hdiv : (n : ℝ) ≤ ‖u‖ ^ 2 / ‖T.toOp u‖ ^ 2 := by
      rw [le_div_iff₀ hTu_norm_pos]
      nlinarith
    linarith
  apply FiniteRankOp.ext
  ext x
  have hdecomp : M.starProjection x + (x - M.starProjection x) = x := add_sub_cancel _ _
  have horth_part : x - M.starProjection x ∈ Mᗮ := by
    rw [← Submodule.starProjection_orthogonal_val]
    exact Mᗮ.starProjection_apply_mem x
  calc T.toOp x
      = T.toOp (M.starProjection x + (x - M.starProjection x)) := by rw [hdecomp]
    _ = T.toOp (M.starProjection x) + T.toOp (x - M.starProjection x) := map_add _ _ _
    _ = M.starProjection x + 0 := by
          rw [hfix _ (M.starProjection_apply_mem x), horth_zero _ horth_part]
    _ = (projOp M).toOp x := add_zero _

/-- **Proposition 3.3 (repaired contractive form)**: For finite-dimensional subspaces $M \le N$,
$\rho(P_N, P_M, P_M)$ is the unique retraction of the inclusion $j : \mathcal{S} P_M \to
\mathcal{S} P_N$ with norm $\le 1$. -/
theorem leftIdeal_unique_retraction_norm_le_one {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    let h : subLE (leftIdealObj M) (leftIdealObj N) := leftIdeal_subLE_iff.mpr hMN
    (incl h ≫ leftIdealRetraction hMN = 𝟙 (leftIdealObj M) ∧ ‖leftIdealRetraction hMN‖ ≤ 1) ∧
      ∀ q : leftIdealObj N ⟶ leftIdealObj M,
        incl h ≫ q = 𝟙 (leftIdealObj M) → ‖q‖ ≤ 1 → q = leftIdealRetraction hMN := by
  intro h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply LeftIdealCat.Hom.ext_val
    intro x
    have hx : x.1.range ≤ M := (mem_leftIdealObj_iff M x.1).mp x.2
    have hincl : (incl h).toFun x = ⟨x.1, h x.2⟩ := rfl
    change ((leftIdealRetraction hMN).toFun ((incl h).toFun x)).1 = x.1
    rw [hincl, leftIdealRetraction, leftIdealHomEquiv_apply_toFun_coe]
    exact (mul_projOp_eq_self_iff x.1).mpr hx
  · rw [leftIdealHom_norm_def, leftIdealRetraction, (leftIdealHomEquiv N M).symm_apply_apply]
    exact norm_projOp_le_one M
  · intro q hq hq_norm
    by_cases hM : M = ⊥
    · apply LeftIdealCat.Hom.ext_val
      intro x
      have h1 : (q.toFun x).1.range ≤ M := (mem_leftIdealObj_iff M (q.toFun x).1).mp (q.toFun x).2
      have h2 : ((leftIdealRetraction hMN).toFun x).1.range ≤ M :=
        (mem_leftIdealObj_iff M ((leftIdealRetraction hMN).toFun x).1).mp
          ((leftIdealRetraction hMN).toFun x).2
      have h1' : (q.toFun x).1.range ≤ ⊥ := hM ▸ h1
      have h2' : ((leftIdealRetraction hMN).toFun x).1.range ≤ ⊥ := hM ▸ h2
      rw [le_bot_iff] at h1' h2'
      have hq0 : (q.toFun x).1 = 0 := by
        apply FiniteRankOp.ext
        apply ContinuousLinearMap.ext
        intro v
        have hv : (q.toFun x).1.toOp v ∈ (⊥ : Submodule 𝕜 H) := by rw [← h1']; exact ⟨v, rfl⟩
        exact (Submodule.mem_bot 𝕜).mp hv
      have hr0 : ((leftIdealRetraction hMN).toFun x).1 = 0 := by
        apply FiniteRankOp.ext
        apply ContinuousLinearMap.ext
        intro v
        have hv : ((leftIdealRetraction hMN).toFun x).1.toOp v ∈ (⊥ : Submodule 𝕜 H) := by
          rw [← h2']; exact ⟨v, rfl⟩
        exact (Submodule.mem_bot 𝕜).mp hv
      exact hq0.trans hr0.symm
    · set T : SubspaceHomOp N M := (leftIdealHomEquiv N M).symm q
      have hq_eq : leftIdealHomEquiv N M T = q := (leftIdealHomEquiv N M).apply_symm_apply q
      have hT_norm : ‖T.1‖ ≤ 1 := hq_norm
      let pM : (leftIdealObj M).carrier :=
        ⟨projOp M, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl _)⟩
      have hcomp_pM := congrArg (fun φ : leftIdealObj M ⟶ leftIdealObj M ↦ (φ.toFun pM).1) hq
      have hPM_T : projOp M * T.1 = projOp M := by
        have h1 : ((incl h ≫ q).toFun pM).1 = projOp M * T.1 := by
          have hincl : (incl h).toFun pM = ⟨pM.1, h pM.2⟩ := rfl
          change (q.toFun ((incl h).toFun pM)).1 = projOp M * T.1
          rw [hincl, ← hq_eq, leftIdealHomEquiv_apply_toFun_coe]
        exact h1.symm.trans hcomp_pM
      have hfix : ∀ m ∈ M, T.1.toOp m = m := by
        intro m hm
        have hpM_m : M.starProjection m = m := M.starProjection_eq_self_iff.mpr hm
        have hev := congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp m) hPM_T
        simp only [FiniteRankOp.mul_apply, projOp_toOp, hpM_m] at hev
        exact hev
      have hT_eq : T.1 = projOp M := eq_projOp_of_norm_le_one_of_range_le hT_norm T.2.2 hfix
      rw [← hq_eq]
      apply LeftIdealCat.Hom.ext_val
      intro x
      rw [leftIdealHomEquiv_apply_toFun_coe, leftIdealRetraction,
        leftIdealHomEquiv_apply_toFun_coe, hT_eq]

/-- **Proposition 3.3 (repaired norm-1 statement)**: When $M \le N$ and $M \neq \perp$,
$\rho(P_N, P_M, P_M)$ is the unique retraction of $j : \mathcal{S} P_M \to \mathcal{S} P_N$
with norm $1$. -/
theorem leftIdeal_unique_retraction_norm_eq_one {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) (hM : M ≠ ⊥) :
    let h : subLE (leftIdealObj M) (leftIdealObj N) := leftIdeal_subLE_iff.mpr hMN
    (incl h ≫ leftIdealRetraction hMN = 𝟙 (leftIdealObj M) ∧ ‖leftIdealRetraction hMN‖ = 1) ∧
      ∀ q : leftIdealObj N ⟶ leftIdealObj M,
        incl h ≫ q = 𝟙 (leftIdealObj M) → ‖q‖ = 1 → q = leftIdealRetraction hMN := by
  intro h
  obtain ⟨⟨hret, _⟩, huniq⟩ := leftIdeal_unique_retraction_norm_le_one hMN
  refine ⟨⟨hret, ?_⟩, fun q hq hnorm ↦ huniq q hq (le_of_eq hnorm)⟩
  rw [leftIdealHom_norm_def, leftIdealRetraction, (leftIdealHomEquiv N M).symm_apply_apply]
  exact norm_projOp_of_ne_bot hM

/-- **Proposition 3.5(2) (repaired contractive form)**: For finite-dimensional subspaces $M \le N$,
$\lambda(P_N, P_M, P_M)$ is the unique retraction of the inclusion $j : P_M \mathcal{S} \to
P_N \mathcal{S}$ with norm $\le 1$. -/
theorem rightIdeal_unique_retraction_norm_le_one {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    let h : subLE (rightIdealObj M) (rightIdealObj N) := rightIdeal_subLE_iff.mpr hMN
    (incl h ≫ rightIdealRetraction hMN = 𝟙 (rightIdealObj M) ∧ ‖rightIdealRetraction hMN‖ ≤ 1) ∧
      ∀ q : rightIdealObj N ⟶ rightIdealObj M,
        incl h ≫ q = 𝟙 (rightIdealObj M) → ‖q‖ ≤ 1 → q = rightIdealRetraction hMN := by
  intro h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply RightIdealCat.Hom.ext_val
    intro x
    have hx : Mᗮ ≤ x.1.ker := (mem_rightIdealObj_iff M x.1).mp x.2
    have hincl : (incl h).toFun x = ⟨x.1, h x.2⟩ := rfl
    change ((rightIdealRetraction hMN).toFun ((incl h).toFun x)).1 = x.1
    rw [hincl, rightIdealRetraction, rightIdealHomEquiv_apply_toFun_coe]
    exact (projOp_mul_eq_self_iff x.1).mpr hx
  · rw [rightIdealHom_norm_def, rightIdealRetraction, (rightIdealHomEquiv N M).symm_apply_apply]
    exact norm_projOp_le_one M
  · intro q hq hq_norm
    by_cases hM : M = ⊥
    · apply RightIdealCat.Hom.ext_val
      intro x
      have h1 : Mᗮ ≤ (q.toFun x).1.ker := (mem_rightIdealObj_iff M (q.toFun x).1).mp (q.toFun x).2
      have h2 : Mᗮ ≤ ((rightIdealRetraction hMN).toFun x).1.ker :=
        (mem_rightIdealObj_iff M ((rightIdealRetraction hMN).toFun x).1).mp
          ((rightIdealRetraction hMN).toFun x).2
      have h1' : (⊥ : Submodule 𝕜 H)ᗮ ≤ (q.toFun x).1.ker := hM ▸ h1
      have h2' : (⊥ : Submodule 𝕜 H)ᗮ ≤ ((rightIdealRetraction hMN).toFun x).1.ker := hM ▸ h2
      rw [Submodule.bot_orthogonal_eq_top, top_le_iff] at h1' h2'
      have hq0 : (q.toFun x).1 = 0 := by
        apply FiniteRankOp.ext
        apply ContinuousLinearMap.ext
        intro v
        have hv : v ∈ (q.toFun x).1.ker := by rw [h1']; exact Submodule.mem_top
        exact hv
      have hr0 : ((rightIdealRetraction hMN).toFun x).1 = 0 := by
        apply FiniteRankOp.ext
        apply ContinuousLinearMap.ext
        intro v
        have hv : v ∈ ((rightIdealRetraction hMN).toFun x).1.ker := by
          rw [h2']; exact Submodule.mem_top
        exact hv
      exact hq0.trans hr0.symm
    · set T : SubspaceHomOp M N := (rightIdealHomEquiv N M).symm q
      have hq_eq : rightIdealHomEquiv N M T = q := (rightIdealHomEquiv N M).apply_symm_apply q
      have hT_norm : ‖T.1‖ ≤ 1 := hq_norm
      let pN : (rightIdealObj N).carrier :=
        ⟨projOp N, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl _)⟩
      have hqpN_eq : (q.toFun pN).1 = T.1 := by
        have h1 : (q.toFun pN).1 = T.1 * projOp N := by
          rw [← hq_eq, rightIdealHomEquiv_apply_toFun_coe]
        rw [h1, (mul_projOp_eq_self_iff T.1).mpr T.2.2]
      have hT_ker : Mᗮ ≤ T.1.ker := by
        have hmem : T.1 ∈ (rightIdealObj M).carrier := hqpN_eq ▸ (q.toFun pN).2
        exact (mem_rightIdealObj_iff M T.1).mp hmem
      let pM : (rightIdealObj M).carrier :=
        ⟨projOp M, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl _)⟩
      have hcomp_pM := congrArg (fun ψ : rightIdealObj M ⟶ rightIdealObj M ↦ (ψ.toFun pM).1) hq
      have hT_PM : T.1 * projOp M = projOp M := by
        have h1 : ((incl h ≫ q).toFun pM).1 = T.1 * projOp M := by
          have hincl : (incl h).toFun pM = ⟨pM.1, h pM.2⟩ := rfl
          change (q.toFun ((incl h).toFun pM)).1 = T.1 * projOp M
          rw [hincl, ← hq_eq, rightIdealHomEquiv_apply_toFun_coe]
        exact h1.symm.trans hcomp_pM
      have hfix : ∀ m ∈ M, T.1.toOp m = m := by
        intro m hm
        have hpM_m : M.starProjection m = m := M.starProjection_eq_self_iff.mpr hm
        have hev := congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp m) hT_PM
        simp only [FiniteRankOp.mul_apply, projOp_toOp, hpM_m] at hev
        let y : H := T.1.toOp m
        have hy_orth : y - m ∈ Mᗮ := by
          have horth : y - M.starProjection y ∈ Mᗮ := by
            rw [← Submodule.starProjection_orthogonal_val]
            exact Mᗮ.starProjection_apply_mem y
          rwa [hev] at horth
        have hinner0 : inner 𝕜 m (y - m) = 0 := (Submodule.mem_orthogonal M (y - m)).mp hy_orth m hm
        have hpyth : ‖y‖ ^ 2 = ‖m‖ ^ 2 + ‖y - m‖ ^ 2 := by
          have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero m (y - m) hinner0
          have hsum : m + (y - m) = y := add_sub_cancel m y
          rw [hsum, ← sq, ← sq, ← sq] at h0
          exact h0
        have hyle : ‖y‖ ≤ ‖m‖ := by
          calc ‖T.1.toOp m‖ ≤ ‖T.1.toOp‖ * ‖m‖ := T.1.toOp.le_opNorm m
            _ ≤ 1 * ‖m‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg m)
            _ = ‖m‖ := one_mul ‖m‖
        have hysq : ‖y‖ ^ 2 ≤ ‖m‖ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg y), abs_of_nonneg (norm_nonneg m)])
        have hdiff_zero : ‖y - m‖ = 0 := by
          have hsq0 : ‖y - m‖ ^ 2 ≤ 0 := by linarith
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)
      have hT_eq : T.1 = projOp M := by
        apply FiniteRankOp.ext
        ext x
        have hdecomp : M.starProjection x + (x - M.starProjection x) = x := add_sub_cancel _ _
        have horth_part : x - M.starProjection x ∈ Mᗮ := by
          rw [← Submodule.starProjection_orthogonal_val]
          exact Mᗮ.starProjection_apply_mem x
        have h0 : T.1.toOp (x - M.starProjection x) = 0 := hT_ker horth_part
        calc T.1.toOp x
            = T.1.toOp (M.starProjection x + (x - M.starProjection x)) := by rw [hdecomp]
          _ = T.1.toOp (M.starProjection x) + T.1.toOp (x - M.starProjection x) := map_add _ _ _
          _ = M.starProjection x + 0 := by
                rw [hfix _ (M.starProjection_apply_mem x), h0]
          _ = (projOp M).toOp x := add_zero _
      rw [← hq_eq]
      apply RightIdealCat.Hom.ext_val
      intro x
      rw [rightIdealHomEquiv_apply_toFun_coe, rightIdealRetraction,
        rightIdealHomEquiv_apply_toFun_coe, hT_eq]

/-- **Proposition 3.5(2) (repaired norm-1 statement)**: When $M \le N$ and $M \neq \perp$,
$\lambda(P_N, P_M, P_M)$ is the unique retraction of $j : P_M \mathcal{S} \to P_N \mathcal{S}$
with norm $1$. -/
theorem rightIdeal_unique_retraction_norm_eq_one {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) (hM : M ≠ ⊥) :
    let h : subLE (rightIdealObj M) (rightIdealObj N) := rightIdeal_subLE_iff.mpr hMN
    (incl h ≫ rightIdealRetraction hMN = 𝟙 (rightIdealObj M) ∧ ‖rightIdealRetraction hMN‖ = 1) ∧
      ∀ q : rightIdealObj N ⟶ rightIdealObj M,
        incl h ≫ q = 𝟙 (rightIdealObj M) → ‖q‖ = 1 → q = rightIdealRetraction hMN := by
  intro h
  obtain ⟨⟨hret, _⟩, huniq⟩ := rightIdeal_unique_retraction_norm_le_one hMN
  refine ⟨⟨hret, ?_⟩, fun q hq hnorm ↦ huniq q hq (le_of_eq hnorm)⟩
  rw [rightIdealHom_norm_def, rightIdealRetraction, (rightIdealHomEquiv N M).symm_apply_apply]
  exact norm_projOp_of_ne_bot hM

/-- **Erratum counterexample (Proposition 3.3)**: On $H = \mathbb{R}^2$ with $M = \{0\} \subseteq
N = \mathbb{R}^2$, $\rho(P_N, P_M, P_M)$ has norm $0 \neq 1$, and no retraction of the inclusion
$\mathcal{S} P_{\{0\}} \to \mathcal{S} P_{\mathbb{R}^2}$ has norm $1$. -/
theorem exists_leftIdeal_no_norm_one_retraction_at_bot :
    let H₂ := EuclideanSpace ℝ (Fin 2)
    let M : Submodule ℝ H₂ := ⊥
    let N : Submodule ℝ H₂ := ⊤
    let hMN : M ≤ N := bot_le
    let h : subLE (leftIdealObj M) (leftIdealObj N) := leftIdeal_subLE_iff.mpr hMN
    ‖leftIdealRetraction hMN‖ = 0 ∧
      ¬ ∃ q : leftIdealObj N ⟶ leftIdealObj M, incl h ≫ q = 𝟙 (leftIdealObj M) ∧ ‖q‖ = 1 := by
  intro H₂ M N hMN h
  refine ⟨?_, ?_⟩
  · have hret_val : ((leftIdealHomEquiv N M).symm (leftIdealRetraction hMN) : FiniteRankOp ℝ H₂) =
        projOp M :=
      congrArg Subtype.val ((leftIdealHomEquiv N M).symm_apply_apply _)
    rw [leftIdealHom_norm_def, hret_val, projOp_bot, norm_zero]
  · rintro ⟨q, _, hq1⟩
    set T : SubspaceHomOp N M := (leftIdealHomEquiv N M).symm q
    have hT0 : T.1 = 0 := by
      apply FiniteRankOp.ext
      apply ContinuousLinearMap.ext
      intro v
      have hv : T.1.toOp v ∈ (⊥ : Submodule ℝ H₂) := T.2.2 ⟨v, rfl⟩
      exact hv
    have hq0 : ‖q‖ = 0 := by
      rw [leftIdealHom_norm_def]
      change ‖T.1‖ = 0
      rw [hT0, norm_zero]
    linarith

/-- **Erratum counterexample (Proposition 3.5(2))**: On $H = \mathbb{R}^2$ with $M = \{0\}
\subseteq N = \mathbb{R}^2$, $\lambda(P_N, P_M, P_M)$ has norm $0 \neq 1$, and no retraction of
the inclusion $P_{\{0\}} \mathcal{S} \to P_{\mathbb{R}^2} \mathcal{S}$ has norm $1$. -/
theorem exists_rightIdeal_no_norm_one_retraction_at_bot :
    let H₂ := EuclideanSpace ℝ (Fin 2)
    let M : Submodule ℝ H₂ := ⊥
    let N : Submodule ℝ H₂ := ⊤
    let hMN : M ≤ N := bot_le
    let h : subLE (rightIdealObj M) (rightIdealObj N) := rightIdeal_subLE_iff.mpr hMN
    ‖rightIdealRetraction hMN‖ = 0 ∧
      ¬ ∃ q : rightIdealObj N ⟶ rightIdealObj M, incl h ≫ q = 𝟙 (rightIdealObj M) ∧ ‖q‖ = 1 := by
  intro H₂ M N hMN h
  refine ⟨?_, ?_⟩
  · have hret_val :
        ((rightIdealHomEquiv N M).symm (rightIdealRetraction hMN) : FiniteRankOp ℝ H₂) =
          projOp M :=
      congrArg Subtype.val ((rightIdealHomEquiv N M).symm_apply_apply _)
    rw [rightIdealHom_norm_def, hret_val, projOp_bot, norm_zero]
  · rintro ⟨q, _, hq1⟩
    set T : SubspaceHomOp M N := (rightIdealHomEquiv N M).symm q
    have hT0 : T.1 = 0 := by
      apply FiniteRankOp.ext
      apply ContinuousLinearMap.ext
      intro v
      have hv : v ∈ T.1.ker := T.2.1 (by simp [M])
      exact hv
    have hq0 : ‖q‖ = 0 := by
      rw [rightIdealHom_norm_def]
      change ‖T.1‖ = 0
      rw [hT0, norm_zero]
    linarith

/-- **Proposition 3.4**: For $T \in P_M \mathcal{S} P_N$, $\rho(P_M, T, P_N)$ is an isomorphism in
$\mathscr{L}(\mathcal{S})$ if and only if $T|_M : M \to N$ is a linear isomorphism. -/
theorem leftIdeal_isIso_iff {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp M N) :
    IsIso (leftIdealHomEquiv M N T) ↔ Function.Bijective (restrictToSubspace M N T.2.2) := by
  have hspec := SubspaceHomOp.projOp_mul_mul_projOp T.2
  change IsIso (LeftIdealCat.rMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
    hspec) ↔ _
  rw [LeftIdealCat.isIso_rMor_iff (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) hspec]
  rw [greenR_iff_rightPrincipalIdeal_eq, rightPrincipalIdeal_eq_iff, projOp_ker,
    greenL_iff_leftPrincipalIdeal_eq, leftPrincipalIdeal_eq_iff, projOp_range]
  constructor
  · rintro ⟨hker, hrng⟩
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨m, hm⟩ hmem
      rw [LinearMap.mem_ker, Subtype.ext_iff, restrictToSubspace_apply_coe] at hmem
      have hm_ker : m ∈ Mᗮ := hker ▸ (FiniteRankOp.mem_ker_iff.mpr hmem)
      exact Subtype.ext (Submodule.disjoint_def.mp M.orthogonal_disjoint m hm hm_ker)
    · rintro ⟨y, hyN⟩
      obtain ⟨x, hx⟩ : y ∈ T.1.range := hrng.symm ▸ hyN
      change T.1.toOp x = y at hx
      let m : H := M.starProjection x
      have hmM : m ∈ M := M.starProjection_apply_mem x
      have hxm : x - m ∈ Mᗮ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact Mᗮ.starProjection_apply_mem x
      have hzero : T.1.toOp (x - m) = 0 := T.2.1 hxm
      rw [map_sub, sub_eq_zero] at hzero
      exact ⟨⟨m, hmM⟩, Subtype.ext (hzero.symm.trans hx)⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨le_antisymm ?_ T.2.1, le_antisymm T.2.2 ?_⟩
    · intro x hx
      let m : H := M.starProjection x
      have hmM : m ∈ M := M.starProjection_apply_mem x
      have hxm : x - m ∈ Mᗮ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact Mᗮ.starProjection_apply_mem x
      have hxm0 : T.1.toOp (x - m) = 0 := T.2.1 hxm
      rw [map_sub, FiniteRankOp.mem_ker_iff.mp hx, zero_sub, neg_eq_zero] at hxm0
      have hm0 : (⟨m, hmM⟩ : M) = 0 :=
        hinj (by rw [map_zero]; exact Subtype.ext hxm0)
      have hm_val : m = 0 := congrArg Subtype.val hm0
      have hsub : x - 0 ∈ Mᗮ := hm_val ▸ hxm
      rwa [sub_zero] at hsub
    · intro y hyN
      obtain ⟨m, hm⟩ := hsurj ⟨y, hyN⟩
      exact ⟨m.1, congrArg Subtype.val hm⟩

/-- **Proposition 3.5(3)**: For $T \in P_N \mathcal{S} P_M$, $\lambda(P_M, T, P_N)$ is an
isomorphism in $\mathscr{R}(\mathcal{S})$ if and only if $T|_N : N \to M$ is a linear isomorphism.
-/
theorem rightIdeal_isIso_iff {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp N M) :
    IsIso (rightIdealHomEquiv M N T) ↔ Function.Bijective (restrictToSubspace N M T.2.2) := by
  have hspec := SubspaceHomOp.projOp_mul_mul_projOp T.2
  change IsIso (RightIdealCat.lMor (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) T.1
    hspec) ↔ _
  rw [RightIdealCat.isIso_lMor_iff (isIdempotentElem_projOp M) (isIdempotentElem_projOp N) hspec]
  rw [greenL_iff_leftPrincipalIdeal_eq, leftPrincipalIdeal_eq_iff, projOp_range,
    greenR_iff_rightPrincipalIdeal_eq, rightPrincipalIdeal_eq_iff, projOp_ker]
  rw [and_comm]
  have hL : IsIso (LeftIdealCat.rMor (isIdempotentElem_projOp N) (isIdempotentElem_projOp M) T.1
      hspec) ↔ Function.Bijective (restrictToSubspace N M T.2.2) :=
    leftIdeal_isIso_iff T
  rw [LeftIdealCat.isIso_rMor_iff (isIdempotentElem_projOp N) (isIdempotentElem_projOp M) hspec,
    greenR_iff_rightPrincipalIdeal_eq, rightPrincipalIdeal_eq_iff, projOp_ker,
    greenL_iff_leftPrincipalIdeal_eq, leftPrincipalIdeal_eq_iff, projOp_range] at hL
  exact hL

theorem leftIdeal_incl_eq {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    incl (leftIdeal_subLE_iff.mpr hMN) =
      leftIdealHomEquiv M N ⟨projOp M, by rw [projOp_ker], by rw [projOp_range]; exact hMN⟩ := by
  apply LeftIdealCat.Hom.ext_val
  intro x
  rw [LeftIdealCat.incl_toFun_coe, leftIdealHomEquiv_apply_toFun_coe]
  exact ((mul_projOp_eq_self_iff x.1).mpr ((mem_leftIdealObj_iff M x.1).mp x.2)).symm

theorem rightIdeal_incl_eq {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    incl (rightIdeal_subLE_iff.mpr hMN) = rightIdealHomEquiv M N
        ⟨projOp M, by rw [projOp_ker]; exact Submodule.orthogonal_le hMN,
          by rw [projOp_range]⟩ := by
  apply RightIdealCat.Hom.ext_val
  intro x
  rw [RightIdealCat.incl_toFun_coe, rightIdealHomEquiv_apply_toFun_coe]
  exact ((projOp_mul_eq_self_iff x.1).mpr ((mem_rightIdealObj_iff M x.1).mp x.2)).symm

omit [CompleteSpace H] in
theorem SubspaceHomOp.ker_orthogonal_le {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] (T : SubspaceHomOp M N) :
    T.1.kerᗮ ≤ M := by
  have h1 : T.1.kerᗮ ≤ Mᗮᗮ := Submodule.orthogonal_le T.2.1
  rwa [Submodule.orthogonal_orthogonal] at h1

theorem SubspaceHomOp.mem_ker_orthogonal_range (T : FiniteRankOp 𝕜 H) :
    T ∈ SubspaceHomOp T.kerᗮ T.range := by
  have hker_closed : IsClosed (T.ker : Set H) := T.toOp.isClosed_ker
  have : CompleteSpace T.ker := hker_closed.completeSpace_coe
  exact ⟨by rw [Submodule.orthogonal_orthogonal], le_rfl⟩

/-- **Proposition 3.4 (normal factorization)**: Every morphism $\rho(P_M, T, P_N)$ in
$\mathscr{L}(\mathcal{S})$ factors as
$\rho(P_M, P_U, P_U) \gg \rho(P_U, T, P_V) \gg \rho(P_V, P_V, P_N)$ where $U = Z(T)^\perp \le M$
and $V = R(T) \le N$, with the first factor a retraction, the middle factor an isomorphism, and
the third factor an inclusion. -/
theorem leftIdeal_normal_factorization {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp M N) :
    let U : Submodule 𝕜 H := T.1.kerᗮ
    let V : Submodule 𝕜 H := T.1.range
    have hUM : U ≤ M := SubspaceHomOp.ker_orthogonal_le T
    have hVN : V ≤ N := T.2.2
    have _ : FiniteDimensional 𝕜 U := Submodule.finiteDimensional_of_le hUM
    let q : leftIdealObj M ⟶ leftIdealObj U := leftIdealRetraction hUM
    let u : leftIdealObj U ⟶ leftIdealObj V :=
      leftIdealHomEquiv U V ⟨T.1, SubspaceHomOp.mem_ker_orthogonal_range T.1⟩
    let j : leftIdealObj V ⟶ leftIdealObj N := incl (leftIdeal_subLE_iff.mpr hVN)
    q = leftIdealHomEquiv M U
        ⟨projOp U, by rw [projOp_ker]; exact Submodule.orthogonal_le hUM, by rw [projOp_range]⟩ ∧
      j = leftIdealHomEquiv V N
        ⟨projOp V, by rw [projOp_ker], by rw [projOp_range]; exact hVN⟩ ∧
      IsRetraction q ∧ IsIso u ∧ IsInclusion j ∧
      leftIdealHomEquiv M N T = q ≫ u ≫ j := by
  intro U V hUM hVN hU q u j
  have : CompleteSpace T.1.ker := T.1.toOp.isClosed_ker.completeSpace_coe
  let TU : SubspaceHomOp U V := ⟨T.1, SubspaceHomOp.mem_ker_orthogonal_range T.1⟩
  have hq_ret : IsRetraction q :=
    ⟨leftIdeal_subLE_iff.mpr hUM, (leftIdeal_unique_retraction_norm_le_one hUM).1.1⟩
  have hu_iso : IsIso u := by
    rw [leftIdeal_isIso_iff TU]
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hxU⟩ hmem
      rw [LinearMap.mem_ker, Subtype.ext_iff, restrictToSubspace_apply_coe] at hmem
      exact Subtype.ext (Submodule.disjoint_def.mp T.1.ker.orthogonal_disjoint x hmem hxU)
    · rintro ⟨_, x, rfl⟩
      have hx_orth : x - U.starProjection x ∈ T.1.ker := by
        have h1 : x - U.starProjection x ∈ Uᗮ := by
          rw [← Submodule.starProjection_orthogonal_val]; exact Uᗮ.starProjection_apply_mem x
        rwa [Submodule.orthogonal_orthogonal] at h1
      refine ⟨⟨U.starProjection x, U.starProjection_apply_mem x⟩, Subtype.ext ?_⟩
      change T.1.toOp (U.starProjection x) = T.1.toOp x
      exact (sub_eq_zero.mp (by rw [← map_sub]; exact hx_orth)).symm
  have hfac : leftIdealHomEquiv M N T = q ≫ u ≫ j := by
    apply LeftIdealCat.Hom.ext_val
    intro x
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, LeftIdealCat.incl_toFun_coe,
      leftIdealHomEquiv_apply_toFun_coe, leftIdealHomEquiv_apply_toFun_coe]
    have hq_val : ((q.toFun x).1) = x.1 * projOp U :=
      leftIdealHomEquiv_apply_toFun_coe ⟨projOp U, _⟩ x
    rw [hq_val, mul_assoc, (projOp_mul_eq_self_iff T.1).mpr (by simp [U])]
  exact ⟨rfl, leftIdeal_incl_eq hVN, hq_ret, hu_iso, isInclusion_incl _, hfac⟩

/-- **Proposition 3.5(4) (normal factorization)**: Every morphism $\lambda(P_M, T, P_N)$ in
$\mathscr{R}(\mathcal{S})$ factors as
$\lambda(P_M, P_V, P_V) \gg \lambda(P_V, T, P_U) \gg \lambda(P_U, P_U, P_N)$ where $U = Z(T)^\perp
\le N$ and $V = R(T) \le M$, with the first factor a retraction, the middle factor an isomorphism,
and the third factor an inclusion. -/
theorem rightIdeal_normal_factorization {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (T : SubspaceHomOp N M) :
    let U : Submodule 𝕜 H := T.1.kerᗮ
    let V : Submodule 𝕜 H := T.1.range
    have hUN : U ≤ N := SubspaceHomOp.ker_orthogonal_le T
    have hVM : V ≤ M := T.2.2
    have _ : FiniteDimensional 𝕜 U := Submodule.finiteDimensional_of_le hUN
    let q : rightIdealObj M ⟶ rightIdealObj V := rightIdealRetraction hVM
    let u : rightIdealObj V ⟶ rightIdealObj U :=
      rightIdealHomEquiv V U ⟨T.1, SubspaceHomOp.mem_ker_orthogonal_range T.1⟩
    let j : rightIdealObj U ⟶ rightIdealObj N := incl (rightIdeal_subLE_iff.mpr hUN)
    q = rightIdealHomEquiv M V
        ⟨projOp V, by rw [projOp_ker], by rw [projOp_range]; exact hVM⟩ ∧
      j = rightIdealHomEquiv U N
        ⟨projOp U, by rw [projOp_ker]; exact Submodule.orthogonal_le hUN, by rw [projOp_range]⟩ ∧
      IsRetraction q ∧ IsIso u ∧ IsInclusion j ∧
      rightIdealHomEquiv M N T = q ≫ u ≫ j := by
  intro U V hUN hVM hU q u j
  have : CompleteSpace T.1.ker := T.1.toOp.isClosed_ker.completeSpace_coe
  let TU : SubspaceHomOp U V := ⟨T.1, SubspaceHomOp.mem_ker_orthogonal_range T.1⟩
  have hq_ret : IsRetraction q :=
    ⟨rightIdeal_subLE_iff.mpr hVM, (rightIdeal_unique_retraction_norm_le_one hVM).1.1⟩
  have hu_iso : IsIso u := by
    rw [rightIdeal_isIso_iff TU]
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hxU⟩ hmem
      rw [LinearMap.mem_ker, Subtype.ext_iff, restrictToSubspace_apply_coe] at hmem
      exact Subtype.ext (Submodule.disjoint_def.mp T.1.ker.orthogonal_disjoint x hmem hxU)
    · rintro ⟨_, x, rfl⟩
      have hx_orth : x - U.starProjection x ∈ T.1.ker := by
        have h1 : x - U.starProjection x ∈ Uᗮ := by
          rw [← Submodule.starProjection_orthogonal_val]; exact Uᗮ.starProjection_apply_mem x
        rwa [Submodule.orthogonal_orthogonal] at h1
      refine ⟨⟨U.starProjection x, U.starProjection_apply_mem x⟩, Subtype.ext ?_⟩
      change T.1.toOp (U.starProjection x) = T.1.toOp x
      exact (sub_eq_zero.mp (by rw [← map_sub]; exact hx_orth)).symm
  have hfac : rightIdealHomEquiv M N T = q ≫ u ≫ j := by
    apply RightIdealCat.Hom.ext_val
    intro x
    rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun, RightIdealCat.incl_toFun_coe,
      rightIdealHomEquiv_apply_toFun_coe, rightIdealHomEquiv_apply_toFun_coe]
    have hq_val : ((q.toFun x).1) = projOp V * x.1 :=
      rightIdealHomEquiv_apply_toFun_coe ⟨projOp V, _⟩ x
    rw [hq_val, ← mul_assoc, (mul_projOp_eq_self_iff T.1).mpr le_rfl]
  exact ⟨rfl, rightIdeal_incl_eq hUN, hq_ret, hu_iso, isInclusion_incl _, hfac⟩

end RetractionsAndFactorizations

section ExamplesSection3

/-- **Example 3.1**: On $H = \mathbb{R}^2$, for a line $L_\theta$ at angle $\theta$, the
orthogonal projection $P_\theta$ acts by the symmetric rank-one matrix
$\begin{bmatrix} \cos^2\theta & \cos\theta\sin\theta \\ \cos\theta\sin\theta & \sin^2\theta
\end{bmatrix}$. -/
theorem example_3_1_plane_projections (θ : ℝ) :
    let H₂ := EuclideanSpace ℝ (Fin 2)
    let u : H₂ := !₂[Real.cos θ, Real.sin θ]
    let L : Submodule ℝ H₂ := ℝ ∙ u
    ∀ x : H₂,
      (projOp L).toOp x 0 = Real.cos θ ^ 2 * x 0 + Real.cos θ * Real.sin θ * x 1 ∧
      (projOp L).toOp x 1 = Real.cos θ * Real.sin θ * x 0 + Real.sin θ ^ 2 * x 1 := by
  intro H₂ u L x
  have hu_inner : inner ℝ u u = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, u]
    change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hproj : (projOp L).toOp x = inner ℝ u x • u := by
    change L.starProjection x = inner ℝ u x • u
    have hmem : inner ℝ u x • u ∈ L := Submodule.mem_span_singleton.mpr ⟨inner ℝ u x, rfl⟩
    have horth : x - inner ℝ u x • u ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        hu_inner, real_inner_comm x u]
      ring
    have h1 := L.starProjection_eq_self_iff.mpr hmem
    have h2 := L.starProjection_apply_eq_zero_iff.mpr horth
    rw [map_sub, sub_eq_zero] at h2
    exact h2.trans h1
  have hinner : inner ℝ u x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, u, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hproj, hinner]
  refine ⟨?_, ?_⟩
  · change (Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1) * Real.cos θ = _
    ring
  · change (Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1) * Real.sin θ = _
    ring

/-- **Example 3.1 (objects of $\mathscr{L}(\mathcal{S})$ on $\mathbb{R}^2$)**: On
$H = \mathbb{R}^2$, every object of $\mathscr{L}(\mathcal{S})$ is $\mathcal{S} P_H$,
$\mathcal{S} P_{\{0\}}$, or $\mathcal{S} P_\theta$ for some $0 \le \theta < \pi$. -/
theorem example_3_1_plane_objects
    (I : LeftIdealCat (FiniteRankOp ℝ (EuclideanSpace ℝ (Fin 2)))) :
    let H₂ := EuclideanSpace ℝ (Fin 2)
    I = leftIdealObj (⊤ : Submodule ℝ H₂) ∨
      I = leftIdealObj (⊥ : Submodule ℝ H₂) ∨
      ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi,
        I = leftIdealObj (ℝ ∙ (!₂[Real.cos θ, Real.sin θ] : H₂)) := by
  intro H₂
  obtain ⟨M, _, rfl⟩ := exists_leftIdealObj I
  have hle2 : Module.finrank ℝ M ≤ 2 :=
    (Submodule.finrank_le M).trans_eq finrank_euclideanSpace_fin
  interval_cases hdim : Module.finrank ℝ M
  · have hM0 : M = ⊥ := Submodule.finrank_eq_zero.mp hdim
    subst hM0; exact Or.inr (Or.inl rfl)
  · right; right
    have hne_bot : M ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim
      norm_num at hdim
    obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let u₀ : H₂ := ‖v‖⁻¹ • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    let u : H₂ := if 0 ≤ u₀ 1 then u₀ else -u₀
    have hu_mem : u ∈ M := by
      dsimp only [u]; split_ifs
      · exact M.smul_mem _ hvM
      · exact M.neg_mem (M.smul_mem _ hvM)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs
      · exact hu₀_norm
      · rw [norm_neg]; exact hu₀_norm
    have hu_y_nonneg : 0 ≤ u 1 := by
      dsimp only [u]; split_ifs with h
      · exact h
      · change 0 ≤ -u₀.ofLp 1; linarith
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hu0_lo : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
    have hu0_hi : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    have hspan_eq : ∀ w : H₂, w ≠ 0 → w ∈ M → ℝ ∙ w = M := fun w hw0 hwM ↦
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem w M).mpr hwM)
        ((finrank_span_singleton hw0).trans hdim.symm)
    by_cases hx : u 0 = -1
    · refine ⟨0, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
      have hy0 : u 1 = 0 := by nlinarith
      have hvec : (!₂[Real.cos 0, Real.sin 0] : H₂) = -u := by
        ext i; fin_cases i
        · change Real.cos 0 = -u.ofLp 0; rw [Real.cos_zero, hx]; ring
        · change Real.sin 0 = -u.ofLp 1; rw [Real.sin_zero, hy0]; ring
      have hM_eq : M = ℝ ∙ (!₂[Real.cos 0, Real.sin 0] : H₂) := by
        rw [hvec]
        refine (hspan_eq (-u) (fun h0 ↦ ?_) (M.neg_mem hu_mem)).symm
        have h0' := neg_eq_zero.mp h0
        rw [h0', norm_zero] at hu_norm
        norm_num at hu_norm
      subst hM_eq; rfl
    · refine ⟨Real.arccos (u 0), ⟨Real.arccos_nonneg _, lt_of_le_of_ne (Real.arccos_le_pi _)
        (fun hpi ↦ hx ((Real.cos_arccos hu0_lo hu0_hi).symm.trans
          ((congrArg Real.cos hpi).trans Real.cos_pi)))⟩, ?_⟩
      have hvec : (!₂[Real.cos (Real.arccos (u 0)), Real.sin (Real.arccos (u 0))] : H₂) = u := by
        ext i; fin_cases i
        · simp [Real.cos_arccos hu0_lo hu0_hi]
        · simp [Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith,
            Real.sqrt_sq hu_y_nonneg]
      have hM_eq :
          M = ℝ ∙ (!₂[Real.cos (Real.arccos (u 0)), Real.sin (Real.arccos (u 0))] : H₂) := by
        rw [hvec]
        refine (hspan_eq u (fun h0 ↦ ?_) hu_mem).symm
        rw [h0, norm_zero] at hu_norm
        norm_num at hu_norm
      subst hM_eq; rfl
  · have hMtop : M = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hdim.trans finrank_euclideanSpace_fin.symm)
    subst hMtop; exact Or.inl rfl

/-- **Example 3.2**: On $H = \mathbb{R}^3$ with $M = X$-axis and $N = YZ$-plane, an operator
$T \in \mathcal{S}$ belongs to $\mathcal{S} P_M$ iff its output lies in the $X$-axis, and
represents a morphism $\rho(P_M, T, P_N) : \mathcal{S} P_M \to \mathcal{S} P_N$ iff $T$ vanishes on
the $YZ$-plane and maps into the $YZ$-plane. -/
theorem example_3_2_r3_subspaces :
    let H₃ := EuclideanSpace ℝ (Fin 3)
    let M : Submodule ℝ H₃ := ℝ ∙ (!₂[1, 0, 0] : H₃)
    let N : Submodule ℝ H₃ := Submodule.span ℝ {(!₂[0, 1, 0] : H₃), (!₂[0, 0, 1] : H₃)}
    (∀ T : FiniteRankOp ℝ H₃,
      T ∈ (leftIdealObj M).carrier ↔ ∀ x : H₃, T.toOp x 1 = 0 ∧ T.toOp x 2 = 0) ∧
    (∀ T : FiniteRankOp ℝ H₃,
      T ∈ SubspaceHomOp M N ↔
        (∀ x : H₃, T.toOp x = x 0 • T.toOp !₂[1, 0, 0]) ∧
          (∀ x : H₃, T.toOp x 0 = 0)) := by
  intro H₃ M N
  refine ⟨fun T ↦ ?_, fun T ↦ ?_⟩
  · rw [mem_leftIdealObj_iff]
    constructor
    · intro hrng x
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hrng ⟨x, rfl⟩)
      have hc1 : (c • (!₂[1, 0, 0] : H₃)).ofLp 1 = (T.toOp x).ofLp 1 :=
        congrArg (fun v : H₃ ↦ v.ofLp 1) hc
      have hc2 : (c • (!₂[1, 0, 0] : H₃)).ofLp 2 = (T.toOp x).ofLp 2 :=
        congrArg (fun v : H₃ ↦ v.ofLp 2) hc
      change c * 0 = (T.toOp x).ofLp 1 at hc1
      change c * 0 = (T.toOp x).ofLp 2 at hc2
      exact ⟨by linarith, by linarith⟩
    · rintro hzero _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨T.toOp x 0, ?_⟩
      ext i
      fin_cases i
      · change (T.toOp x).ofLp 0 * 1 = (T.toOp x).ofLp 0; exact mul_one _
      · change (T.toOp x).ofLp 0 * 0 = (T.toOp x).ofLp 1; rw [mul_zero, (hzero x).1]
      · change (T.toOp x).ofLp 0 * 0 = (T.toOp x).ofLp 2; rw [mul_zero, (hzero x).2]
  · rw [mem_subspaceHomOp_iff]
    constructor
    · rintro ⟨hker, hrng⟩
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · let y : H₃ := x - x 0 • !₂[1, 0, 0]
        have hy_orth : y ∈ Mᗮ := by
          rw [Submodule.mem_orthogonal]
          rintro _ hv
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [Fin.sum_univ_three, dotProduct, star_trivial, y]
          change (x.ofLp 0 - x.ofLp 0 * 1) * (c * 1) +
            (x.ofLp 1 - x.ofLp 0 * 0) * (c * 0) +
            (x.ofLp 2 - x.ofLp 0 * 0) * (c * 0) = 0
          ring
        have hy0 : T.toOp y = 0 := hker hy_orth
        simp only [y, map_sub, map_smul, sub_eq_zero] at hy0
        exact hy0
      · have hxN : T.toOp x ∈ N := hrng ⟨x, rfl⟩
        rw [Submodule.mem_span_pair] at hxN
        obtain ⟨a, b, hab⟩ := hxN
        have hab0 : (a • (!₂[0, 1, 0] : H₃) + b • (!₂[0, 0, 1] : H₃)).ofLp 0 =
            (T.toOp x).ofLp 0 :=
          congrArg (fun v : H₃ ↦ v.ofLp 0) hab
        change a * 0 + b * 0 = (T.toOp x).ofLp 0 at hab0
        linarith
    · rintro ⟨hcol, hrow⟩
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hx0 : x 0 = 0 := by
          have h1 := (Submodule.mem_orthogonal M x).mp hx !₂[1, 0, 0]
            (Submodule.subset_span rfl)
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          simpa [Fin.sum_univ_three, dotProduct] using h1
        rw [FiniteRankOp.mem_ker_iff, hcol x, hx0, zero_smul]
      · rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_pair]
        refine ⟨T.toOp x 1, T.toOp x 2, ?_⟩
        ext i
        fin_cases i
        · change (T.toOp x).ofLp 1 * 0 + (T.toOp x).ofLp 2 * 0 = (T.toOp x).ofLp 0
          rw [mul_zero, mul_zero, add_zero, hrow x]
        · change (T.toOp x).ofLp 1 * 1 + (T.toOp x).ofLp 2 * 0 = (T.toOp x).ofLp 1
          ring
        · change (T.toOp x).ofLp 1 * 0 + (T.toOp x).ofLp 2 * 1 = (T.toOp x).ofLp 2
          ring

end ExamplesSection3

end Papers.arxiv_2310_19613
