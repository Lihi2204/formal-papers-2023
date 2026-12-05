module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali, Fahed Zulfeqarr, Akhil Prakash, and
   Prabhat Kumar, "Matrix representations of linear transformations on bicomplex space",
   arXiv:2312.00361 (v1), https://arxiv.org/abs/2312.00361v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00361.Preliminaries

/-!
# Bicomplex Linear Operators and Bicomplex Linear Transformations

This module formalizes the Peirce submodule decomposition of arbitrary modules over the bicomplex
algebra $\mathbb{C}_2$, the induced splitting of $\mathbb{C}_2$-linear operators and
$\mathbb{C}_2$-linear transformations into idempotent component maps, the resulting module and
endomorphism-algebra isomorphisms, and the concrete specialization to coordinate spaces
$\mathbb{C}_2^n \to \mathbb{C}_2^m$ from `arXiv:2312.00361v1`.

## Main declarations

- `Bicomplex.peirceSubmodule₁`, `Bicomplex.peirceSubmodule₂`: the complementary Peirce submodules
  $V_1 = e_1 V$ and $V_2 = e_2 V$ of any $\mathbb{C}_2$-module $V$.
- `Bicomplex.isCompl_peirceSubmodule`, `Bicomplex.peirceProdEquiv`: the internal direct-sum
  complementarity $V = V_1 \oplus V_2$ and bundled $\mathbb{C}_2$-linear isomorphism
  $V \simeq_{\mathbb{C}_2} V_1 \times V_2$.
- `Bicomplex.peirceMap₁`, `Bicomplex.peirceMap₂`, `Bicomplex.peirceCodMap₁`,
  `Bicomplex.peirceCodMap₂`, `Bicomplex.peirceRestrictMap₁`, `Bicomplex.peirceRestrictMap₂`:
  the Peirce component transformations $T_1 = e_1 T$ and $T_2 = e_2 T$ valued in $V'$, restricted
  in codomain to $V'_1, V'_2$, and restricted in both domain and codomain to
  $V_1 \to V'_1$ and $V_2 \to V'_2$.
- `Bicomplex.peirceHomEquiv`, `Bicomplex.peirceEndAlgEquiv`: the $\mathbb{C}_2$-linear splitting
  $\mathrm{Hom}_{\mathbb{C}_2}(V, V') \simeq_{\mathbb{C}_2} \mathrm{Hom}_{\mathbb{C}_2}(V_1, V'_1)
  \times \mathrm{Hom}_{\mathbb{C}_2}(V_2, V'_2)$ and $\mathbb{C}_2$-algebra isomorphism
  $\mathrm{End}_{\mathbb{C}_2}(V) \simeq_{\mathbb{C}_2} \mathrm{End}_{\mathbb{C}_2}(V_1) \times
  \mathrm{End}_{\mathbb{C}_2}(V_2)$.
- `Bicomplex.peirceVecEquiv₁`, `Bicomplex.peirceVecEquiv₂`, `Bicomplex.bicomplexVecHomEquiv`:
  coordinate identifications $e_1 \mathbb{C}_1^n \simeq_{\mathbb{C}} \mathbb{C}^n$,
  $e_2 \mathbb{C}_1^n \simeq_{\mathbb{C}} \mathbb{C}^n$, and the $\mathbb{C}$-linear equivalence
  between $\mathbb{C}_2$-linear maps $\mathbb{C}_2^n \to \mathbb{C}_2^m$ and pairs of
  $\mathbb{C}$-linear maps $\mathbb{C}^n \to \mathbb{C}^m$.
- `Bicomplex.vecMinus_apply_embedVec_vecMinus`, `Bicomplex.vecPlus_apply_embedVec_vecPlus`,
  `Bicomplex.counterexampleRemark24Map`, `Bicomplex.counterexampleRemark24_ne`,
  `Bicomplex.exists_bicomplex_linearMap_apply_embedVec_vecMinus_ne`,
  `Bicomplex.forall_apply_embedVec_vecMinus_eq_iff`: projected component identities, concrete
  counterexample to the unprojected evaluation step, and exact invariance criterion.

## Source correspondence

Corresponds to Section 2 ("Bicomplex linear operator and bicomplex linear transformation",
lines 188–304) of `main.tex` (`arXiv:2312.00361v1`):

- Bicomplex linear operators on $V$ and $\mathbb{C}_2$-module operations on $\mathrm{End}(V)$
  (`main.tex` lines 189–197): `Bicomplex.isLinearMap_bicomplex_iff`,
  `Bicomplex.bicomplex_end_add_apply`, `Bicomplex.bicomplex_end_smul_apply`.
- Bicomplex linear transformations $T \colon V \to V'$ (`main.tex` lines 217–224,
  `\label{definition2.2}`): `Bicomplex.bicomplex_linearMap_add_apply`,
  `Bicomplex.bicomplex_linearMap_smul_apply`, `Bicomplex.isLinearMap_bicomplex_of_complex`.
- Peirce submodules $V_1 = e_1 V$, $V_2 = e_2 V$ and direct-sum decomposition $V = V_1 \oplus V_2$
  (`main.tex` lines 198–202, 225–233): `Bicomplex.peirceSubmodule₁`,
  `Bicomplex.peirceSubmodule₂`, `Bicomplex.coe_peirceSubmodule₁`,
  `Bicomplex.coe_peirceSubmodule₂`, `Bicomplex.mem_peirceSubmodule₁_iff`,
  `Bicomplex.mem_peirceSubmodule₂_iff`, `Bicomplex.eq_e₁_smul_add_e₂_smul_module`,
  `Bicomplex.eq_e₁_smul_peirce_add_e₂_smul_peirce`, `Bicomplex.peirce_decomp_unique`,
  `Bicomplex.peirceSubmodule_inf_eq_bot`, `Bicomplex.peirceSubmodule_sup_eq_top`,
  `Bicomplex.isCompl_peirceSubmodule`, `Bicomplex.peirceProdEquiv`.
- Peirce component operators and transformations $T_1, T_2$, decomposition $T = e_1 T_1 + e_2 T_2$,
  action on $e_1 v_1 + e_2 v_2$, and two-way correspondence with pairs $(T_1|_{V_1}, T_2|_{V_2})$
  (`main.tex` lines 203–216, 233–248, 303): `Bicomplex.peirceMap₁`, `Bicomplex.peirceMap₂`,
  `Bicomplex.peirceCodMap₁`, `Bicomplex.peirceCodMap₂`, `Bicomplex.peirceRestrictMap₁`,
  `Bicomplex.peirceRestrictMap₂`, `Bicomplex.peirceMap₁Linear`, `Bicomplex.peirceMap₂Linear`,
  `Bicomplex.peirceCodMap₁Linear`, `Bicomplex.peirceCodMap₂Linear`,
  `Bicomplex.peirceRestrictMap₁Linear`, `Bicomplex.peirceRestrictMap₂Linear`,
  `Bicomplex.e₁_smul_peirceMap₁_add_e₂_smul_peirceMap₂`, `Bicomplex.peirceMap₁_add_peirceMap₂`,
  `Bicomplex.apply_e₁_smul_add_e₂_smul`,
  `Bicomplex.apply_eq_e₁_smul_peirceMap₁_add_e₂_smul_peirceMap₂`,
  `Bicomplex.peirceMap₁_mem_peirceSubmodule₁`, `Bicomplex.peirceMap₂_mem_peirceSubmodule₂`,
  `Bicomplex.peirceHomEquiv`, `Bicomplex.peirceMap₁_comp`, `Bicomplex.peirceMap₂_comp`,
  `Bicomplex.peirceEndAlgEquiv`.
- Coordinate specialization $V = \mathbb{C}_2^n$, $V' = \mathbb{C}_2^m$, $V_1 = e_1 \mathbb{C}_1^n$,
  $V_2 = e_2 \mathbb{C}_1^n$, and componentwise evaluation chains (`main.tex` lines 249–303):
  `Bicomplex.coe_peirceSubmodule₁_vec`, `Bicomplex.coe_peirceSubmodule₂_vec`,
  `Bicomplex.peirceVecEquiv₁`, `Bicomplex.peirceVecEquiv₂`, `Bicomplex.bicomplexVecHomEquiv`,
  `Bicomplex.e₁_smul_apply_vecMinus_add_e₂_smul_apply_vecPlus_eq`,
  `Bicomplex.e₁_smul_apply_embedVec_vecMinus`, `Bicomplex.e₂_smul_apply_embedVec_vecPlus`,
  `Bicomplex.apply_e₁_smul_embedVec_vecMinus`, `Bicomplex.apply_e₂_smul_embedVec_vecPlus`,
  `Bicomplex.peirceMap₁_vec_eq_e₁_smul_embedVec_vecMinus`,
  `Bicomplex.peirceMap₁_vec_eq_e₁_smul_apply_vecMinus`,
  `Bicomplex.peirceMap₁_vec_eq_apply_e₁_smul_vecMinus`,
  `Bicomplex.peirceMap₁_vec_eq_peirceMap₁_e₁_smul_vecMinus`,
  `Bicomplex.peirceMap₁_vec_eq_peirceMap₁_vecMinus`,
  `Bicomplex.peirceMap₂_vec_eq_e₂_smul_embedVec_vecPlus`,
  `Bicomplex.peirceMap₂_vec_eq_e₂_smul_apply_vecPlus`,
  `Bicomplex.peirceMap₂_vec_eq_apply_e₂_smul_vecPlus`,
  `Bicomplex.peirceMap₂_vec_eq_peirceMap₂_e₂_smul_vecPlus`,
  `Bicomplex.peirceMap₂_vec_eq_peirceMap₂_vecPlus`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00361

namespace Bicomplex

/-! ### 1. Bicomplex modules, Peirce submodules, and direct-sum splitting -/

section SingleModule

variable {V : Type*} [AddCommGroup V] [Module Bicomplex V]

/-- Pointwise addition of bicomplex linear operators on a $\mathbb{C}_2$-module $V$. -/
theorem bicomplex_end_add_apply (T S : Module.End Bicomplex V) (v : V) :
    (T + S) v = T v + S v := rfl

/-- Pointwise $\mathbb{C}_2$-scalar multiplication on bicomplex linear operators on $V$. -/
theorem bicomplex_end_smul_apply (α : Bicomplex) (T : Module.End Bicomplex V) (v : V) :
    (α • T) v = α • T v := rfl

/-- Idempotence of $e_1$-scalar multiplication on a $\mathbb{C}_2$-module:
$e_1 (e_1 v) = e_1 v$. -/
@[simp]
theorem e₁_smul_e₁_smul (v : V) : e₁ • (e₁ • v) = e₁ • v := by
  rw [smul_smul, e₁_mul_e₁]

/-- Idempotence of $e_2$-scalar multiplication on a $\mathbb{C}_2$-module:
$e_2 (e_2 v) = e_2 v$. -/
@[simp]
theorem e₂_smul_e₂_smul (v : V) : e₂ • (e₂ • v) = e₂ • v := by
  rw [smul_smul, e₂_mul_e₂]

/-- Orthogonality of $e_1$-scalar and $e_2$-scalar multiplication on a $\mathbb{C}_2$-module:
$e_1 (e_2 v) = 0$. -/
@[simp]
theorem e₁_smul_e₂_smul (v : V) : e₁ • (e₂ • v) = 0 := by
  rw [smul_smul, e₁_mul_e₂, zero_smul]

/-- Orthogonality of $e_2$-scalar and $e_1$-scalar multiplication on a $\mathbb{C}_2$-module:
$e_2 (e_1 v) = 0$. -/
@[simp]
theorem e₂_smul_e₁_smul (v : V) : e₂ • (e₁ • v) = 0 := by
  rw [smul_smul, e₂_mul_e₁, zero_smul]

/-- Every element $v$ of a $\mathbb{C}_2$-module decomposes as $v = e_1 v + e_2 v$. -/
theorem eq_e₁_smul_add_e₂_smul_module (v : V) : v = e₁ • v + e₂ • v := by
  rw [← add_smul, e₁_add_e₂, one_smul]

/-- Every element $v$ of a $\mathbb{C}_2$-module satisfies $v = e_1 (e_1 v) + e_2 (e_2 v)$. -/
theorem eq_e₁_smul_peirce_add_e₂_smul_peirce (v : V) :
    v = e₁ • (e₁ • v) + e₂ • (e₂ • v) := by
  rw [e₁_smul_e₁_smul, e₂_smul_e₂_smul, ← eq_e₁_smul_add_e₂_smul_module]

variable (V) in
/-- The first Peirce submodule $V_1 = e_1 V$ of a bicomplex module $V$, realized as the range of
scalar multiplication by $e_1$. -/
noncomputable def peirceSubmodule₁ : Submodule Bicomplex V :=
  LinearMap.range (DistribSMul.toLinearMap Bicomplex V e₁)

variable (V) in
/-- The second Peirce submodule $V_2 = e_2 V$ of a bicomplex module $V$, realized as the range of
scalar multiplication by $e_2$. -/
noncomputable def peirceSubmodule₂ : Submodule Bicomplex V :=
  LinearMap.range (DistribSMul.toLinearMap Bicomplex V e₂)

variable (V) in
lemma peirceSubmodule₁_def :
    peirceSubmodule₁ V = LinearMap.range (DistribSMul.toLinearMap Bicomplex V e₁) := rfl

variable (V) in
lemma peirceSubmodule₂_def :
    peirceSubmodule₂ V = LinearMap.range (DistribSMul.toLinearMap Bicomplex V e₂) := rfl

variable (V) in
/-- Set-level description of the first Peirce submodule:
$V_1 = \{w \in V : \exists v \in V,\, e_1 v = w\}$. -/
theorem coe_peirceSubmodule₁ :
    (peirceSubmodule₁ V : Set V) = { w | ∃ v : V, e₁ • v = w } := rfl

variable (V) in
/-- Set-level description of the second Peirce submodule:
$V_2 = \{w \in V : \exists v \in V,\, e_2 v = w\}$. -/
theorem coe_peirceSubmodule₂ :
    (peirceSubmodule₂ V : Set V) = { w | ∃ v : V, e₂ • v = w } := rfl

@[simp]
theorem mem_peirceSubmodule₁_iff {w : V} : w ∈ peirceSubmodule₁ V ↔ e₁ • w = w := by
  rw [peirceSubmodule₁_def, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ e₁_smul_e₁_smul v, fun hw ↦ ⟨w, hw⟩⟩

@[simp]
theorem mem_peirceSubmodule₂_iff {w : V} : w ∈ peirceSubmodule₂ V ↔ e₂ • w = w := by
  rw [peirceSubmodule₂_def, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ e₂_smul_e₂_smul v, fun hw ↦ ⟨w, hw⟩⟩

/-- Membership in $V_1 = e_1 V$ is equivalent to annihilation by $e_2$. -/
theorem mem_peirceSubmodule₁_iff_e₂_smul_eq_zero {w : V} :
    w ∈ peirceSubmodule₁ V ↔ e₂ • w = 0 := by
  rw [mem_peirceSubmodule₁_iff]
  refine ⟨fun hw ↦ by rw [← hw, e₂_smul_e₁_smul], fun hw ↦ ?_⟩
  conv_rhs => rw [eq_e₁_smul_add_e₂_smul_module w]
  rw [hw, add_zero]

/-- Membership in $V_2 = e_2 V$ is equivalent to annihilation by $e_1$. -/
theorem mem_peirceSubmodule₂_iff_e₁_smul_eq_zero {w : V} :
    w ∈ peirceSubmodule₂ V ↔ e₁ • w = 0 := by
  rw [mem_peirceSubmodule₂_iff]
  refine ⟨fun hw ↦ by rw [← hw, e₁_smul_e₂_smul], fun hw ↦ ?_⟩
  conv_rhs => rw [eq_e₁_smul_add_e₂_smul_module w]
  rw [hw, zero_add]

/-- For every $v \in V$, the projection $e_1 v$ belongs to the first Peirce submodule $V_1$. -/
theorem e₁_smul_mem_peirceSubmodule₁ (v : V) : e₁ • v ∈ peirceSubmodule₁ V := by simp

/-- For every $v \in V$, the projection $e_2 v$ belongs to the second Peirce submodule $V_2$. -/
theorem e₂_smul_mem_peirceSubmodule₂ (v : V) : e₂ • v ∈ peirceSubmodule₂ V := by simp

@[simp] lemma e₁_smul_coe_peirceSubmodule₁ (x : ↥(peirceSubmodule₁ V)) : e₁ • (x : V) = x :=
  mem_peirceSubmodule₁_iff.mp x.2

@[simp] lemma e₂_smul_coe_peirceSubmodule₁ (x : ↥(peirceSubmodule₁ V)) : e₂ • (x : V) = 0 :=
  mem_peirceSubmodule₁_iff_e₂_smul_eq_zero.mp x.2

@[simp] lemma e₂_smul_coe_peirceSubmodule₂ (y : ↥(peirceSubmodule₂ V)) : e₂ • (y : V) = y :=
  mem_peirceSubmodule₂_iff.mp y.2

@[simp] lemma e₁_smul_coe_peirceSubmodule₂ (y : ↥(peirceSubmodule₂ V)) : e₁ • (y : V) = 0 :=
  mem_peirceSubmodule₂_iff_e₁_smul_eq_zero.mp y.2

/-- Uniqueness of Peirce decomposition: if $v_1, w_1 \in V_1$ and $v_2, w_2 \in V_2$, then
$v_1 + v_2 = w_1 + w_2$ if and only if $v_1 = w_1$ and $v_2 = w_2$. -/
theorem peirce_decomp_unique {v₁ v₂ w₁ w₂ : V}
    (hv₁ : v₁ ∈ peirceSubmodule₁ V) (hv₂ : v₂ ∈ peirceSubmodule₂ V)
    (hw₁ : w₁ ∈ peirceSubmodule₁ V) (hw₂ : w₂ ∈ peirceSubmodule₂ V) :
    v₁ + v₂ = w₁ + w₂ ↔ v₁ = w₁ ∧ v₂ = w₂ := by
  constructor
  · intro h
    have h₁ : e₁ • (v₁ + v₂) = e₁ • (w₁ + w₂) := congr_arg (e₁ • ·) h
    have h₂ : e₂ • (v₁ + v₂) = e₂ • (w₁ + w₂) := congr_arg (e₂ • ·) h
    rw [smul_add, smul_add, mem_peirceSubmodule₁_iff.mp hv₁, mem_peirceSubmodule₁_iff.mp hw₁,
      mem_peirceSubmodule₂_iff_e₁_smul_eq_zero.mp hv₂,
      mem_peirceSubmodule₂_iff_e₁_smul_eq_zero.mp hw₂, add_zero, add_zero] at h₁
    rw [smul_add, smul_add, mem_peirceSubmodule₂_iff.mp hv₂, mem_peirceSubmodule₂_iff.mp hw₂,
      mem_peirceSubmodule₁_iff_e₂_smul_eq_zero.mp hv₁,
      mem_peirceSubmodule₁_iff_e₂_smul_eq_zero.mp hw₁, zero_add, zero_add] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The two Peirce submodules $V_1$ and $V_2$ intersect trivially: $V_1 \cap V_2 = \{0\}$. -/
@[simp]
theorem peirceSubmodule_inf_eq_bot : peirceSubmodule₁ V ⊓ peirceSubmodule₂ V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hw₁, hw₂⟩
  rw [eq_e₁_smul_add_e₂_smul_module w, mem_peirceSubmodule₂_iff_e₁_smul_eq_zero.mp hw₂,
    mem_peirceSubmodule₁_iff_e₂_smul_eq_zero.mp hw₁, add_zero]

/-- The two Peirce submodules $V_1$ and $V_2$ span the entire module: $V_1 + V_2 = V$. -/
@[simp]
theorem peirceSubmodule_sup_eq_top : peirceSubmodule₁ V ⊔ peirceSubmodule₂ V = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [eq_e₁_smul_add_e₂_smul_module v]
  exact Submodule.add_mem_sup (e₁_smul_mem_peirceSubmodule₁ v) (e₂_smul_mem_peirceSubmodule₂ v)

/-- The Peirce submodules $V_1 = e_1 V$ and $V_2 = e_2 V$ are complementary submodules of $V$,
giving the internal direct sum $V = V_1 \oplus V_2$. -/
theorem isCompl_peirceSubmodule : IsCompl (peirceSubmodule₁ V) (peirceSubmodule₂ V) :=
  ⟨disjoint_iff.mpr peirceSubmodule_inf_eq_bot, codisjoint_iff.mpr peirceSubmodule_sup_eq_top⟩

variable (V) in
/-- Canonical $\mathbb{C}_2$-linear equivalence $V \simeq_{\mathbb{C}_2} V_1 \times V_2$ sending
$v \mapsto (e_1 v, e_2 v)$ with inverse $(v_1, v_2) \mapsto v_1 + v_2$. -/
noncomputable def peirceProdEquiv :
    V ≃ₗ[Bicomplex] ↥(peirceSubmodule₁ V) × ↥(peirceSubmodule₂ V) where
  toFun v := (⟨e₁ • v, e₁_smul_mem_peirceSubmodule₁ v⟩, ⟨e₂ • v, e₂_smul_mem_peirceSubmodule₂ v⟩)
  invFun p := (p.1 : V) + (p.2 : V)
  left_inv v := (eq_e₁_smul_add_e₂_smul_module v).symm
  right_inv p := by ext <;> simp [smul_add]
  map_add' u v := by ext <;> simp [smul_add]
  map_smul' α v := by ext <;> simp [smul_comm e₁ α, smul_comm e₂ α]

variable (V) in
lemma peirceProdEquiv_def (v : V) :
    peirceProdEquiv V v =
      (⟨e₁ • v, e₁_smul_mem_peirceSubmodule₁ v⟩, ⟨e₂ • v, e₂_smul_mem_peirceSubmodule₂ v⟩) := rfl

@[simp] lemma peirceProdEquiv_apply_fst_coe (v : V) :
    ((peirceProdEquiv V v).1 : V) = e₁ • v := rfl

@[simp] lemma peirceProdEquiv_apply_snd_coe (v : V) :
    ((peirceProdEquiv V v).2 : V) = e₂ • v := rfl

@[simp] lemma peirceProdEquiv_symm_apply (p : ↥(peirceSubmodule₁ V) × ↥(peirceSubmodule₂ V)) :
    (peirceProdEquiv V).symm p = (p.1 : V) + (p.2 : V) := rfl

end SingleModule

/-! ### 2. Bicomplex linear transformations and Peirce component maps -/

section TwoModules

variable {V V' : Type*} [AddCommGroup V] [Module Bicomplex V]
  [AddCommGroup V'] [Module Bicomplex V']

/-- A map $f \colon V \to V'$ between $\mathbb{C}_2$-modules is a bicomplex linear transformation
if and only if it preserves addition and $\mathbb{C}_2$-scalar multiplication. -/
theorem isLinearMap_bicomplex_iff (f : V → V') :
    IsLinearMap Bicomplex f ↔
      (∀ u v : V, f (u + v) = f u + f v) ∧ ∀ (α : Bicomplex) (u : V), f (α • u) = α • f u :=
  ⟨fun h ↦ ⟨h.map_add, h.map_smul⟩, fun ⟨hadd, hsmul⟩ ↦ ⟨hadd, hsmul⟩⟩

/-- Pointwise addition of bicomplex linear transformations $V \to V'$. -/
theorem bicomplex_linearMap_add_apply (T S : V →ₗ[Bicomplex] V') (v : V) :
    (T + S) v = T v + S v := rfl

/-- Pointwise $\mathbb{C}_2$-scalar multiplication on bicomplex linear transformations
$V \to V'$. -/
theorem bicomplex_linearMap_smul_apply (α : Bicomplex) (T : V →ₗ[Bicomplex] V') (v : V) :
    (α • T) v = α • T v := rfl

/-- A $\mathbb{C}$-linear map between $\mathbb{C}_2$-modules (with compatible complex scalar
towers) is $\mathbb{C}_2$-linear if and only if it commutes with $e_1$-scalar multiplication. -/
theorem isLinearMap_bicomplex_of_complex
    [Module ℂ V] [IsScalarTower ℂ Bicomplex V]
    [Module ℂ V'] [IsScalarTower ℂ Bicomplex V'] (f : V →ₗ[ℂ] V') :
    IsLinearMap Bicomplex (f : V → V') ↔ ∀ v : V, f (e₁ • v) = e₁ • f v := by
  constructor
  · exact fun hf v ↦ hf.map_smul e₁ v
  · intro he₁
    have he₂ : ∀ v : V, f (e₂ • v) = e₂ • f v := fun v ↦ by
      have hsum : f (e₁ • v + e₂ • v) = e₁ • f v + e₂ • f v := by
        rw [← eq_e₁_smul_add_e₂_smul_module v, ← eq_e₁_smul_add_e₂_smul_module (f v)]
      rwa [f.map_add, he₁ v, add_right_inj] at hsum
    refine ⟨f.map_add, fun α v ↦ ?_⟩
    rw [eq_idemMinus_smul_add_idemPlus_smul α, add_smul, f.map_add, smul_assoc, smul_assoc,
      f.map_smul, f.map_smul, he₁ v, he₂ v, ← smul_assoc, ← smul_assoc, ← add_smul]

/-- First Peirce component transformation $T_1 = e_1 T \colon V \to V'$ of a bicomplex linear
transformation $T \colon V \to V'$. -/
noncomputable def peirceMap₁ (T : V →ₗ[Bicomplex] V') : V →ₗ[Bicomplex] V' := e₁ • T

/-- Second Peirce component transformation $T_2 = e_2 T \colon V \to V'$ of a bicomplex linear
transformation $T \colon V \to V'$. -/
noncomputable def peirceMap₂ (T : V →ₗ[Bicomplex] V') : V →ₗ[Bicomplex] V' := e₂ • T

lemma peirceMap₁_def (T : V →ₗ[Bicomplex] V') : peirceMap₁ T = e₁ • T := rfl
lemma peirceMap₂_def (T : V →ₗ[Bicomplex] V') : peirceMap₂ T = e₂ • T := rfl

@[simp] lemma peirceMap₁_apply (T : V →ₗ[Bicomplex] V') (v : V) : peirceMap₁ T v = e₁ • T v := rfl
@[simp] lemma peirceMap₂_apply (T : V →ₗ[Bicomplex] V') (v : V) : peirceMap₂ T v = e₂ • T v := rfl
@[simp] lemma peirceMap₁_zero : peirceMap₁ (0 : V →ₗ[Bicomplex] V') = 0 := by simp [peirceMap₁_def]
@[simp] lemma peirceMap₂_zero : peirceMap₂ (0 : V →ₗ[Bicomplex] V') = 0 := by simp [peirceMap₂_def]

@[simp] lemma peirceMap₁_add (T S : V →ₗ[Bicomplex] V') :
    peirceMap₁ (T + S) = peirceMap₁ T + peirceMap₁ S := smul_add e₁ T S

@[simp] lemma peirceMap₂_add (T S : V →ₗ[Bicomplex] V') :
    peirceMap₂ (T + S) = peirceMap₂ T + peirceMap₂ S := smul_add e₂ T S

@[simp] lemma peirceMap₁_smul (α : Bicomplex) (T : V →ₗ[Bicomplex] V') :
    peirceMap₁ (α • T) = α • peirceMap₁ T := smul_comm e₁ α T

@[simp] lemma peirceMap₂_smul (α : Bicomplex) (T : V →ₗ[Bicomplex] V') :
    peirceMap₂ (α • T) = α • peirceMap₂ T := smul_comm e₂ α T

@[simp] lemma e₁_smul_peirceMap₁ (T : V →ₗ[Bicomplex] V') : e₁ • peirceMap₁ T = peirceMap₁ T := by
  rw [peirceMap₁_def, e₁_smul_e₁_smul]

@[simp] lemma e₂_smul_peirceMap₁ (T : V →ₗ[Bicomplex] V') : e₂ • peirceMap₁ T = 0 := by
  rw [peirceMap₁_def, e₂_smul_e₁_smul]

@[simp] lemma e₂_smul_peirceMap₂ (T : V →ₗ[Bicomplex] V') : e₂ • peirceMap₂ T = peirceMap₂ T := by
  rw [peirceMap₂_def, e₂_smul_e₂_smul]

@[simp] lemma e₁_smul_peirceMap₂ (T : V →ₗ[Bicomplex] V') : e₁ • peirceMap₂ T = 0 := by
  rw [peirceMap₂_def, e₁_smul_e₂_smul]

@[simp] lemma peirceMap₁_peirceMap₁ (T : V →ₗ[Bicomplex] V') :
    peirceMap₁ (peirceMap₁ T) = peirceMap₁ T := e₁_smul_peirceMap₁ T

@[simp] lemma peirceMap₁_peirceMap₂ (T : V →ₗ[Bicomplex] V') :
    peirceMap₁ (peirceMap₂ T) = 0 := e₁_smul_peirceMap₂ T

@[simp] lemma peirceMap₂_peirceMap₁ (T : V →ₗ[Bicomplex] V') :
    peirceMap₂ (peirceMap₁ T) = 0 := e₂_smul_peirceMap₁ T

@[simp] lemma peirceMap₂_peirceMap₂ (T : V →ₗ[Bicomplex] V') :
    peirceMap₂ (peirceMap₂ T) = peirceMap₂ T := e₂_smul_peirceMap₂ T

/-- Every bicomplex linear transformation $T \colon V \to V'$ decomposes as $T = T_1 + T_2$. -/
theorem peirceMap₁_add_peirceMap₂ (T : V →ₗ[Bicomplex] V') : peirceMap₁ T + peirceMap₂ T = T := by
  rw [peirceMap₁_def, peirceMap₂_def, ← eq_e₁_smul_add_e₂_smul_module]

/-- Every bicomplex linear transformation $T \colon V \to V'$ satisfies the idempotent operator
decomposition $T = e_1 T_1 + e_2 T_2$. -/
theorem e₁_smul_peirceMap₁_add_e₂_smul_peirceMap₂ (T : V →ₗ[Bicomplex] V') :
    e₁ • peirceMap₁ T + e₂ • peirceMap₂ T = T := by
  rw [e₁_smul_peirceMap₁, e₂_smul_peirceMap₂, peirceMap₁_add_peirceMap₂]

/-- Decomposition of the action of $T \colon V \to V'$ on any linear combination
$e_1 v_1 + e_2 v_2$: $T(e_1 v_1 + e_2 v_2) = e_1 T_1(v_1) + e_2 T_2(v_2)$. -/
theorem apply_e₁_smul_add_e₂_smul (T : V →ₗ[Bicomplex] V') (v₁ v₂ : V) :
    T (e₁ • v₁ + e₂ • v₂) = e₁ • peirceMap₁ T v₁ + e₂ • peirceMap₂ T v₂ := by
  rw [map_add, map_smul, map_smul, peirceMap₁_apply, peirceMap₂_apply, e₁_smul_e₁_smul,
    e₂_smul_e₂_smul]

/-- Decomposition of $T(v)$ for an element $v = e_1 v_1 + e_2 v_2 \in V$:
$T(v) = e_1 T_1(v_1) + e_2 T_2(v_2)$. -/
theorem apply_eq_of_eq_e₁_smul_add_e₂_smul (T : V →ₗ[Bicomplex] V') {v v₁ v₂ : V}
    (hv : v = e₁ • v₁ + e₂ • v₂) :
    T v = e₁ • peirceMap₁ T v₁ + e₂ • peirceMap₂ T v₂ := by
  rw [hv, apply_e₁_smul_add_e₂_smul]

/-- Canonical Peirce action decomposition $T(v) = e_1 T_1(e_1 v) + e_2 T_2(e_2 v)$ for every
$v \in V$. -/
theorem apply_eq_e₁_smul_peirceMap₁_add_e₂_smul_peirceMap₂ (T : V →ₗ[Bicomplex] V') (v : V) :
    T v = e₁ • peirceMap₁ T (e₁ • v) + e₂ • peirceMap₂ T (e₂ • v) := by
  conv_lhs => rw [eq_e₁_smul_peirce_add_e₂_smul_peirce v]
  exact apply_e₁_smul_add_e₂_smul T (e₁ • v) (e₂ • v)

/-- Every value of $T_1 = e_1 T$ belongs to the first Peirce submodule $V'_1 = e_1 V'$. -/
theorem peirceMap₁_mem_peirceSubmodule₁ (T : V →ₗ[Bicomplex] V') (v : V) :
    peirceMap₁ T v ∈ peirceSubmodule₁ V' :=
  e₁_smul_mem_peirceSubmodule₁ (T v)

/-- Every value of $T_2 = e_2 T$ belongs to the second Peirce submodule $V'_2 = e_2 V'$. -/
theorem peirceMap₂_mem_peirceSubmodule₂ (T : V →ₗ[Bicomplex] V') (v : V) :
    peirceMap₂ T v ∈ peirceSubmodule₂ V' :=
  e₂_smul_mem_peirceSubmodule₂ (T v)

/-- Any bicomplex linear transformation $T \colon V \to V'$ maps $V_1$ into $V'_1$. -/
theorem apply_mem_peirceSubmodule₁_of_mem (T : V →ₗ[Bicomplex] V') {v : V}
    (hv : v ∈ peirceSubmodule₁ V) : T v ∈ peirceSubmodule₁ V' := by
  rw [← mem_peirceSubmodule₁_iff.mp hv, map_smul]
  exact e₁_smul_mem_peirceSubmodule₁ (T v)

/-- Any bicomplex linear transformation $T \colon V \to V'$ maps $V_2$ into $V'_2$. -/
theorem apply_mem_peirceSubmodule₂_of_mem (T : V →ₗ[Bicomplex] V') {v : V}
    (hv : v ∈ peirceSubmodule₂ V) : T v ∈ peirceSubmodule₂ V' := by
  rw [← mem_peirceSubmodule₂_iff.mp hv, map_smul]
  exact e₂_smul_mem_peirceSubmodule₂ (T v)

/-- First Peirce component transformation $T_1 \colon V \to V'_1$ with codomain restricted to
$V'_1 = e_1 V'$. -/
noncomputable def peirceCodMap₁ (T : V →ₗ[Bicomplex] V') :
    V →ₗ[Bicomplex] ↥(peirceSubmodule₁ V') :=
  LinearMap.codRestrict (peirceSubmodule₁ V') (peirceMap₁ T) (peirceMap₁_mem_peirceSubmodule₁ T)

/-- Second Peirce component transformation $T_2 \colon V \to V'_2$ with codomain restricted to
$V'_2 = e_2 V'$. -/
noncomputable def peirceCodMap₂ (T : V →ₗ[Bicomplex] V') :
    V →ₗ[Bicomplex] ↥(peirceSubmodule₂ V') :=
  LinearMap.codRestrict (peirceSubmodule₂ V') (peirceMap₂ T) (peirceMap₂_mem_peirceSubmodule₂ T)

lemma peirceCodMap₁_def (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₁ T =
      LinearMap.codRestrict (peirceSubmodule₁ V') (peirceMap₁ T)
        (peirceMap₁_mem_peirceSubmodule₁ T) := rfl

lemma peirceCodMap₂_def (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₂ T =
      LinearMap.codRestrict (peirceSubmodule₂ V') (peirceMap₂ T)
        (peirceMap₂_mem_peirceSubmodule₂ T) := rfl

@[simp] lemma coe_peirceCodMap₁_apply (T : V →ₗ[Bicomplex] V') (v : V) :
    (peirceCodMap₁ T v : V') = e₁ • T v := rfl

@[simp] lemma coe_peirceCodMap₂_apply (T : V →ₗ[Bicomplex] V') (v : V) :
    (peirceCodMap₂ T v : V') = e₂ • T v := rfl

@[simp] lemma subtype_comp_peirceCodMap₁ (T : V →ₗ[Bicomplex] V') :
    (peirceSubmodule₁ V').subtype.comp (peirceCodMap₁ T) = peirceMap₁ T := rfl

@[simp] lemma subtype_comp_peirceCodMap₂ (T : V →ₗ[Bicomplex] V') :
    (peirceSubmodule₂ V').subtype.comp (peirceCodMap₂ T) = peirceMap₂ T := rfl

/-- Restriction $T_1|_{V_1} \colon V_1 \to V'_1$ of the first Peirce component transformation to
the first Peirce submodules. -/
noncomputable def peirceRestrictMap₁ (T : V →ₗ[Bicomplex] V') :
    ↥(peirceSubmodule₁ V) →ₗ[Bicomplex] ↥(peirceSubmodule₁ V') :=
  (peirceCodMap₁ T).comp (peirceSubmodule₁ V).subtype

/-- Restriction $T_2|_{V_2} \colon V_2 \to V'_2$ of the second Peirce component transformation to
the second Peirce submodules. -/
noncomputable def peirceRestrictMap₂ (T : V →ₗ[Bicomplex] V') :
    ↥(peirceSubmodule₂ V) →ₗ[Bicomplex] ↥(peirceSubmodule₂ V') :=
  (peirceCodMap₂ T).comp (peirceSubmodule₂ V).subtype

lemma peirceRestrictMap₁_def (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁ T = (peirceCodMap₁ T).comp (peirceSubmodule₁ V).subtype := rfl

lemma peirceRestrictMap₂_def (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂ T = (peirceCodMap₂ T).comp (peirceSubmodule₂ V).subtype := rfl

/-- On $V_1$, the restricted first Peirce map $T_1|_{V_1}$ agrees with $T$. -/
@[simp]
theorem coe_peirceRestrictMap₁_apply (T : V →ₗ[Bicomplex] V') (x : ↥(peirceSubmodule₁ V)) :
    (peirceRestrictMap₁ T x : V') = T (x : V) := by
  change e₁ • T (x : V) = T (x : V)
  rw [← map_smul, e₁_smul_coe_peirceSubmodule₁]

/-- On $V_2$, the restricted second Peirce map $T_2|_{V_2}$ agrees with $T$. -/
@[simp]
theorem coe_peirceRestrictMap₂_apply (T : V →ₗ[Bicomplex] V') (y : ↥(peirceSubmodule₂ V)) :
    (peirceRestrictMap₂ T y : V') = T (y : V) := by
  change e₂ • T (y : V) = T (y : V)
  rw [← map_smul, e₂_smul_coe_peirceSubmodule₂]

/-- Coercing $T_1|_{V_1}(x)$ into $V'$ equals $T_1(x)$. -/
theorem coe_peirceRestrictMap₁_eq_peirceMap₁ (T : V →ₗ[Bicomplex] V')
    (x : ↥(peirceSubmodule₁ V)) :
    (peirceRestrictMap₁ T x : V') = peirceMap₁ T (x : V) := rfl

/-- Coercing $T_2|_{V_2}(y)$ into $V'$ equals $T_2(y)$. -/
theorem coe_peirceRestrictMap₂_eq_peirceMap₂ (T : V →ₗ[Bicomplex] V')
    (y : ↥(peirceSubmodule₂ V)) :
    (peirceRestrictMap₂ T y : V') = peirceMap₂ T (y : V) := rfl

@[simp] lemma peirceRestrictMap₁_zero : peirceRestrictMap₁ (0 : V →ₗ[Bicomplex] V') = 0 := by
  ext x; simp

@[simp] lemma peirceRestrictMap₂_zero : peirceRestrictMap₂ (0 : V →ₗ[Bicomplex] V') = 0 := by
  ext y; simp

@[simp] lemma peirceRestrictMap₁_add (T S : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁ (T + S) = peirceRestrictMap₁ T + peirceRestrictMap₁ S := by ext x; simp

@[simp] lemma peirceRestrictMap₂_add (T S : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂ (T + S) = peirceRestrictMap₂ T + peirceRestrictMap₂ S := by ext y; simp

@[simp] lemma peirceRestrictMap₁_smul (α : Bicomplex) (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁ (α • T) = α • peirceRestrictMap₁ T := by ext x; simp

@[simp] lemma peirceRestrictMap₂_smul (α : Bicomplex) (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂ (α • T) = α • peirceRestrictMap₂ T := by ext y; simp

/-- Bundled $\mathbb{C}_2$-linear projection $T \mapsto T_1 = e_1 T$ on
$\mathrm{Hom}_{\mathbb{C}_2}(V, V')$. -/
noncomputable def peirceMap₁Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex] (V →ₗ[Bicomplex] V') where
  toFun := peirceMap₁
  map_add' := peirceMap₁_add
  map_smul' := peirceMap₁_smul

/-- Bundled $\mathbb{C}_2$-linear projection $T \mapsto T_2 = e_2 T$ on
$\mathrm{Hom}_{\mathbb{C}_2}(V, V')$. -/
noncomputable def peirceMap₂Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex] (V →ₗ[Bicomplex] V') where
  toFun := peirceMap₂
  map_add' := peirceMap₂_add
  map_smul' := peirceMap₂_smul

/-- Bundled $\mathbb{C}_2$-linear assignment $T \mapsto T_1 \in \mathrm{Hom}_{\mathbb{C}_2}(V,
V'_1)$. -/
noncomputable def peirceCodMap₁Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex] (V →ₗ[Bicomplex] ↥(peirceSubmodule₁ V')) where
  toFun := peirceCodMap₁
  map_add' T S := by ext v; simp [smul_add]
  map_smul' α T := by ext v; simp [smul_comm e₁ α]

/-- Bundled $\mathbb{C}_2$-linear assignment $T \mapsto T_2 \in \mathrm{Hom}_{\mathbb{C}_2}(V,
V'_2)$. -/
noncomputable def peirceCodMap₂Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex] (V →ₗ[Bicomplex] ↥(peirceSubmodule₂ V')) where
  toFun := peirceCodMap₂
  map_add' T S := by ext v; simp [smul_add]
  map_smul' α T := by ext v; simp [smul_comm e₂ α]

/-- Bundled $\mathbb{C}_2$-linear restriction $T \mapsto T_1|_{V_1} \in
\mathrm{Hom}_{\mathbb{C}_2}(V_1, V'_1)$. -/
noncomputable def peirceRestrictMap₁Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex]
      (↥(peirceSubmodule₁ V) →ₗ[Bicomplex] ↥(peirceSubmodule₁ V')) where
  toFun := peirceRestrictMap₁
  map_add' := peirceRestrictMap₁_add
  map_smul' := peirceRestrictMap₁_smul

/-- Bundled $\mathbb{C}_2$-linear restriction $T \mapsto T_2|_{V_2} \in
\mathrm{Hom}_{\mathbb{C}_2}(V_2, V'_2)$. -/
noncomputable def peirceRestrictMap₂Linear :
    (V →ₗ[Bicomplex] V') →ₗ[Bicomplex]
      (↥(peirceSubmodule₂ V) →ₗ[Bicomplex] ↥(peirceSubmodule₂ V')) where
  toFun := peirceRestrictMap₂
  map_add' := peirceRestrictMap₂_add
  map_smul' := peirceRestrictMap₂_smul

lemma peirceMap₁Linear_def (T : V →ₗ[Bicomplex] V') : peirceMap₁Linear T = peirceMap₁ T := rfl
lemma peirceMap₂Linear_def (T : V →ₗ[Bicomplex] V') : peirceMap₂Linear T = peirceMap₂ T := rfl
lemma peirceCodMap₁Linear_def (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₁Linear T = peirceCodMap₁ T := rfl
lemma peirceCodMap₂Linear_def (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₂Linear T = peirceCodMap₂ T := rfl
lemma peirceRestrictMap₁Linear_def (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁Linear T = peirceRestrictMap₁ T := rfl
lemma peirceRestrictMap₂Linear_def (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂Linear T = peirceRestrictMap₂ T := rfl

@[simp] lemma peirceMap₁Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceMap₁Linear T = peirceMap₁ T := rfl

@[simp] lemma peirceMap₂Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceMap₂Linear T = peirceMap₂ T := rfl

@[simp] lemma peirceCodMap₁Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₁Linear T = peirceCodMap₁ T := rfl

@[simp] lemma peirceCodMap₂Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceCodMap₂Linear T = peirceCodMap₂ T := rfl

@[simp] lemma peirceRestrictMap₁Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁Linear T = peirceRestrictMap₁ T := rfl

@[simp] lemma peirceRestrictMap₂Linear_apply (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂Linear T = peirceRestrictMap₂ T := rfl

/-- Two-way $\mathbb{C}_2$-linear equivalence between bicomplex linear transformations
$T \colon V \to V'$ and pairs of $\mathbb{C}_2$-linear maps
$(T_1 \colon V_1 \to V'_1,\, T_2 \colon V_2 \to V'_2)$ on the Peirce submodules. -/
noncomputable def peirceHomEquiv :
    (V →ₗ[Bicomplex] V') ≃ₗ[Bicomplex]
      (↥(peirceSubmodule₁ V) →ₗ[Bicomplex] ↥(peirceSubmodule₁ V')) ×
        (↥(peirceSubmodule₂ V) →ₗ[Bicomplex] ↥(peirceSubmodule₂ V')) where
  toFun T := (peirceRestrictMap₁ T, peirceRestrictMap₂ T)
  invFun P :=
    ((peirceSubmodule₁ V').subtype.comp
      (P.1.comp ((LinearMap.fst Bicomplex _ _).comp (peirceProdEquiv V).toLinearMap))) +
    ((peirceSubmodule₂ V').subtype.comp
      (P.2.comp ((LinearMap.snd Bicomplex _ _).comp (peirceProdEquiv V).toLinearMap)))
  left_inv T := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.fst_apply, LinearMap.snd_apply,
      coe_peirceRestrictMap₁_apply, coe_peirceRestrictMap₂_apply, peirceProdEquiv_apply_fst_coe,
      peirceProdEquiv_apply_snd_coe]
    rw [← map_add, ← eq_e₁_smul_add_e₂_smul_module]
  right_inv P := by
    ext x
    · simp only [coe_peirceRestrictMap₁_apply, LinearMap.add_apply, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply,
        LinearMap.snd_apply]
      have hx₁ : (peirceProdEquiv V (x : V)).1 = x := Subtype.ext (e₁_smul_coe_peirceSubmodule₁ x)
      have hx₂ : (peirceProdEquiv V (x : V)).2 = 0 := Subtype.ext (e₂_smul_coe_peirceSubmodule₁ x)
      rw [hx₁, hx₂, map_zero, Submodule.coe_zero, add_zero]
    · simp only [coe_peirceRestrictMap₂_apply, LinearMap.add_apply, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply,
        LinearMap.snd_apply]
      have hy₁ : (peirceProdEquiv V (x : V)).1 = 0 := Subtype.ext (e₁_smul_coe_peirceSubmodule₂ x)
      have hy₂ : (peirceProdEquiv V (x : V)).2 = x := Subtype.ext (e₂_smul_coe_peirceSubmodule₂ x)
      rw [hy₁, hy₂, map_zero, Submodule.coe_zero, zero_add]
  map_add' T S := Prod.ext (peirceRestrictMap₁_add T S) (peirceRestrictMap₂_add T S)
  map_smul' α T := Prod.ext (peirceRestrictMap₁_smul α T) (peirceRestrictMap₂_smul α T)

lemma peirceHomEquiv_def (T : V →ₗ[Bicomplex] V') :
    peirceHomEquiv T = (peirceRestrictMap₁ T, peirceRestrictMap₂ T) := rfl

@[simp] lemma peirceHomEquiv_apply (T : V →ₗ[Bicomplex] V') :
    peirceHomEquiv T = (peirceRestrictMap₁ T, peirceRestrictMap₂ T) := rfl

@[simp] lemma peirceHomEquiv_symm_apply_apply
    (P : (↥(peirceSubmodule₁ V) →ₗ[Bicomplex] ↥(peirceSubmodule₁ V')) ×
      (↥(peirceSubmodule₂ V) →ₗ[Bicomplex] ↥(peirceSubmodule₂ V'))) (v : V) :
    peirceHomEquiv.symm P v =
      (P.1 (peirceProdEquiv V v).1 : V') + (P.2 (peirceProdEquiv V v).2 : V') := rfl

/-- Explicit idempotent combination formula for reconstructing $T \colon V \to V'$ from a pair of
Peirce submodule transformations $(S_1, S_2)$. -/
theorem peirceHomEquiv_symm_apply_eq_e₁_smul_add_e₂_smul
    (P : (↥(peirceSubmodule₁ V) →ₗ[Bicomplex] ↥(peirceSubmodule₁ V')) ×
      (↥(peirceSubmodule₂ V) →ₗ[Bicomplex] ↥(peirceSubmodule₂ V'))) (v : V) :
    peirceHomEquiv.symm P v =
      e₁ • (P.1 (peirceProdEquiv V v).1 : V') + e₂ • (P.2 (peirceProdEquiv V v).2 : V') := by
  rw [e₁_smul_coe_peirceSubmodule₁, e₂_smul_coe_peirceSubmodule₂, peirceHomEquiv_symm_apply_apply]

end TwoModules

/-! ### 3. Composition compatibility and endomorphism-algebra splitting -/

section Composition

variable {V V' V'' : Type*} [AddCommGroup V] [Module Bicomplex V]
  [AddCommGroup V'] [Module Bicomplex V'] [AddCommGroup V''] [Module Bicomplex V'']

/-- Functoriality of the first Peirce component transformation under composition:
$(S \circ T)_1 = S_1 \circ T_1$. -/
theorem peirceMap₁_comp (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    peirceMap₁ (S.comp T) = (peirceMap₁ S).comp (peirceMap₁ T) := by
  ext v; simp [map_smul]

/-- Functoriality of the second Peirce component transformation under composition:
$(S \circ T)_2 = S_2 \circ T_2$. -/
theorem peirceMap₂_comp (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    peirceMap₂ (S.comp T) = (peirceMap₂ S).comp (peirceMap₂ T) := by
  ext v; simp [map_smul]

/-- Orthogonality of opposite Peirce component transformations under composition:
$S_1 \circ T_2 = 0$. -/
@[simp]
theorem peirceMap₁_comp_peirceMap₂ (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    (peirceMap₁ S).comp (peirceMap₂ T) = 0 := by
  ext v; simp [map_smul]

/-- Orthogonality of opposite Peirce component transformations under composition:
$S_2 \circ T_1 = 0$. -/
@[simp]
theorem peirceMap₂_comp_peirceMap₁ (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    (peirceMap₂ S).comp (peirceMap₁ T) = 0 := by
  ext v; simp [map_smul]

/-- Functoriality of the restricted first Peirce transformation under composition:
$(S \circ T)_1|_{V_1} = S_1|_{V'_1} \circ T_1|_{V_1}$. -/
theorem peirceRestrictMap₁_comp (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₁ (S.comp T) = (peirceRestrictMap₁ S).comp (peirceRestrictMap₁ T) := by
  ext x; simp

/-- Functoriality of the restricted second Peirce transformation under composition:
$(S \circ T)_2|_{V_2} = S_2|_{V'_2} \circ T_2|_{V_2}$. -/
theorem peirceRestrictMap₂_comp (S : V' →ₗ[Bicomplex] V'') (T : V →ₗ[Bicomplex] V') :
    peirceRestrictMap₂ (S.comp T) = (peirceRestrictMap₂ S).comp (peirceRestrictMap₂ T) := by
  ext y; simp

end Composition

section Endomorphisms

variable {V : Type*} [AddCommGroup V] [Module Bicomplex V]

@[simp] theorem peirceRestrictMap₁_id :
    peirceRestrictMap₁ (LinearMap.id : Module.End Bicomplex V) = LinearMap.id := by ext x; simp

@[simp] theorem peirceRestrictMap₂_id :
    peirceRestrictMap₂ (LinearMap.id : Module.End Bicomplex V) = LinearMap.id := by ext y; simp

/-- Multiplicativity of `peirceMap₁` on the bicomplex endomorphism algebra
$\mathrm{End}_{\mathbb{C}_2}(V)$. -/
theorem peirceMap₁_mul (S T : Module.End Bicomplex V) :
    peirceMap₁ (S * T) = peirceMap₁ S * peirceMap₁ T := peirceMap₁_comp S T

/-- Multiplicativity of `peirceMap₂` on the bicomplex endomorphism algebra
$\mathrm{End}_{\mathbb{C}_2}(V)$. -/
theorem peirceMap₂_mul (S T : Module.End Bicomplex V) :
    peirceMap₂ (S * T) = peirceMap₂ S * peirceMap₂ T := peirceMap₂_comp S T

/-- Multiplicativity of `peirceRestrictMap₁` on $\mathrm{End}_{\mathbb{C}_2}(V)$. -/
@[simp]
theorem peirceRestrictMap₁_mul (S T : Module.End Bicomplex V) :
    peirceRestrictMap₁ (S * T) = peirceRestrictMap₁ S * peirceRestrictMap₁ T :=
  peirceRestrictMap₁_comp S T

/-- Multiplicativity of `peirceRestrictMap₂` on $\mathrm{End}_{\mathbb{C}_2}(V)$. -/
@[simp]
theorem peirceRestrictMap₂_mul (S T : Module.End Bicomplex V) :
    peirceRestrictMap₂ (S * T) = peirceRestrictMap₂ S * peirceRestrictMap₂ T :=
  peirceRestrictMap₂_comp S T

@[simp] theorem peirceRestrictMap₁_one : peirceRestrictMap₁ (1 : Module.End Bicomplex V) = 1 :=
  peirceRestrictMap₁_id

@[simp] theorem peirceRestrictMap₂_one : peirceRestrictMap₂ (1 : Module.End Bicomplex V) = 1 :=
  peirceRestrictMap₂_id

variable (V) in
/-- The $\mathbb{C}_2$-algebra isomorphism splitting the bicomplex operator algebra
$\mathrm{End}_{\mathbb{C}_2}(V)$ into the product of the operator algebras on its Peirce
submodules:
$\mathrm{End}_{\mathbb{C}_2}(V) \simeq_{\mathbb{C}_2} \mathrm{End}_{\mathbb{C}_2}(V_1) \times
\mathrm{End}_{\mathbb{C}_2}(V_2)$. -/
noncomputable def peirceEndAlgEquiv :
    Module.End Bicomplex V ≃ₐ[Bicomplex]
      Module.End Bicomplex ↥(peirceSubmodule₁ V) ×
        Module.End Bicomplex ↥(peirceSubmodule₂ V) :=
  AlgEquiv.ofLinearEquiv peirceHomEquiv
    (Prod.ext peirceRestrictMap₁_one peirceRestrictMap₂_one)
    fun S T ↦ Prod.ext (peirceRestrictMap₁_mul S T) (peirceRestrictMap₂_mul S T)

lemma peirceEndAlgEquiv_def (T : Module.End Bicomplex V) :
    peirceEndAlgEquiv V T = (peirceRestrictMap₁ T, peirceRestrictMap₂ T) := rfl

@[simp] lemma peirceEndAlgEquiv_apply (T : Module.End Bicomplex V) :
    peirceEndAlgEquiv V T = (peirceRestrictMap₁ T, peirceRestrictMap₂ T) := rfl

@[simp] lemma peirceEndAlgEquiv_symm_apply
    (P : Module.End Bicomplex ↥(peirceSubmodule₁ V) ×
      Module.End Bicomplex ↥(peirceSubmodule₂ V)) :
    (peirceEndAlgEquiv V).symm P = peirceHomEquiv.symm P := rfl

@[simp] lemma toLinearEquiv_peirceEndAlgEquiv :
    (peirceEndAlgEquiv V).toLinearEquiv = peirceHomEquiv := rfl

end Endomorphisms

/-! ### 4. Coordinate specialization to `Fin n → Bicomplex` -/

section CoordinateSpace

/-- In coordinate space $\mathbb{C}_2^n$, the first Peirce submodule $V_1 = e_1 \mathbb{C}_2^n$
coincides with $e_1 \mathbb{C}_1^n = \{e_1 x : x \in \mathbb{C}^n\}$. -/
theorem coe_peirceSubmodule₁_vec (n : ℕ) :
    (peirceSubmodule₁ (Fin n → Bicomplex) : Set (Fin n → Bicomplex)) =
      { ξ | ∃ x : Fin n → ℂ, e₁ • embedVec x = ξ } := by
  ext ξ
  simp only [SetLike.mem_coe, mem_peirceSubmodule₁_iff, Set.mem_ofPred_eq]
  exact ⟨fun hξ ↦ ⟨vecMinus ξ, (e₁_smul_vec ξ).symm.trans hξ⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ e₁_smul_e₁_smul (embedVec x)⟩

/-- In coordinate space $\mathbb{C}_2^n$, the second Peirce submodule $V_2 = e_2 \mathbb{C}_2^n$
coincides with $e_2 \mathbb{C}_1^n = \{e_2 y : y \in \mathbb{C}^n\}$. -/
theorem coe_peirceSubmodule₂_vec (n : ℕ) :
    (peirceSubmodule₂ (Fin n → Bicomplex) : Set (Fin n → Bicomplex)) =
      { ξ | ∃ y : Fin n → ℂ, e₂ • embedVec y = ξ } := by
  ext ξ
  simp only [SetLike.mem_coe, mem_peirceSubmodule₂_iff, Set.mem_ofPred_eq]
  exact ⟨fun hξ ↦ ⟨vecPlus ξ, (e₂_smul_vec ξ).symm.trans hξ⟩,
    fun ⟨y, hy⟩ ↦ hy ▸ e₂_smul_e₂_smul (embedVec y)⟩

/-- Characterization of membership in $e_1 \mathbb{C}_1^n \le \mathbb{C}_2^n$ by vanishing of the
second idempotent vector component $\xi^+ = 0$. -/
theorem mem_peirceSubmodule₁_vec_iff_vecPlus_eq_zero {n : ℕ} {ξ : Fin n → Bicomplex} :
    ξ ∈ peirceSubmodule₁ (Fin n → Bicomplex) ↔ vecPlus ξ = 0 := by
  rw [mem_peirceSubmodule₁_iff_e₂_smul_eq_zero, e₂_smul_vec]
  simpa using (e₁_smul_embedVec_add_e₂_smul_embedVec_eq_zero_iff (x₁ := 0) (x₂ := vecPlus ξ))

/-- Characterization of membership in $e_2 \mathbb{C}_1^n \le \mathbb{C}_2^n$ by vanishing of the
first idempotent vector component $\xi^- = 0$. -/
theorem mem_peirceSubmodule₂_vec_iff_vecMinus_eq_zero {n : ℕ} {ξ : Fin n → Bicomplex} :
    ξ ∈ peirceSubmodule₂ (Fin n → Bicomplex) ↔ vecMinus ξ = 0 := by
  rw [mem_peirceSubmodule₂_iff_e₁_smul_eq_zero, e₁_smul_vec]
  simpa using (e₁_smul_embedVec_add_e₂_smul_embedVec_eq_zero_iff (x₁ := vecMinus ξ) (x₂ := 0))

/-- Canonical $\mathbb{C}$-linear equivalence $e_1 \mathbb{C}_1^n \simeq_{\mathbb{C}} \mathbb{C}^n$
sending $\xi \in V_1$ to $\xi^-$ with inverse $x \mapsto e_1 x$. -/
noncomputable def peirceVecEquiv₁ {n : ℕ} :
    ↥(peirceSubmodule₁ (Fin n → Bicomplex)) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun ξ := vecMinus (ξ : Fin n → Bicomplex)
  invFun x := ⟨e₁ • embedVec x, e₁_smul_mem_peirceSubmodule₁ (embedVec x)⟩
  left_inv ξ := Subtype.ext ((e₁_smul_vec ξ.1).symm.trans (e₁_smul_coe_peirceSubmodule₁ ξ))
  right_inv x := by simp
  map_add' ξ η := map_add vecMinus ξ.1 η.1
  map_smul' z ξ := AlgHom.map_smul_of_tower vecMinus z ξ.1

/-- Canonical $\mathbb{C}$-linear equivalence $e_2 \mathbb{C}_1^n \simeq_{\mathbb{C}} \mathbb{C}^n$
sending $\xi \in V_2$ to $\xi^+$ with inverse $y \mapsto e_2 y$. -/
noncomputable def peirceVecEquiv₂ {n : ℕ} :
    ↥(peirceSubmodule₂ (Fin n → Bicomplex)) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun ξ := vecPlus (ξ : Fin n → Bicomplex)
  invFun y := ⟨e₂ • embedVec y, e₂_smul_mem_peirceSubmodule₂ (embedVec y)⟩
  left_inv ξ := Subtype.ext ((e₂_smul_vec ξ.1).symm.trans (e₂_smul_coe_peirceSubmodule₂ ξ))
  right_inv y := by simp
  map_add' ξ η := map_add vecPlus ξ.1 η.1
  map_smul' z ξ := AlgHom.map_smul_of_tower vecPlus z ξ.1

lemma peirceVecEquiv₁_def {n : ℕ} (ξ : ↥(peirceSubmodule₁ (Fin n → Bicomplex))) :
    peirceVecEquiv₁ ξ = vecMinus (ξ : Fin n → Bicomplex) := rfl

lemma peirceVecEquiv₂_def {n : ℕ} (ξ : ↥(peirceSubmodule₂ (Fin n → Bicomplex))) :
    peirceVecEquiv₂ ξ = vecPlus (ξ : Fin n → Bicomplex) := rfl

@[simp] lemma peirceVecEquiv₁_apply {n : ℕ} (ξ : ↥(peirceSubmodule₁ (Fin n → Bicomplex))) :
    peirceVecEquiv₁ ξ = vecMinus (ξ : Fin n → Bicomplex) := rfl

@[simp] lemma peirceVecEquiv₂_apply {n : ℕ} (ξ : ↥(peirceSubmodule₂ (Fin n → Bicomplex))) :
    peirceVecEquiv₂ ξ = vecPlus (ξ : Fin n → Bicomplex) := rfl

@[simp] lemma coe_peirceVecEquiv₁_symm_apply {n : ℕ} (x : Fin n → ℂ) :
    (peirceVecEquiv₁.symm x : Fin n → Bicomplex) = e₁ • embedVec x := rfl

@[simp] lemma coe_peirceVecEquiv₂_symm_apply {n : ℕ} (y : Fin n → ℂ) :
    (peirceVecEquiv₂.symm y : Fin n → Bicomplex) = e₂ • embedVec y := rfl

/-- Idempotent action identity on $\mathbb{C}_2^n$: for any $\mathbb{C}_2$-linear transformation
$T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$ and $\xi \in \mathbb{C}_2^n$,
$e_1 T(\xi^-) + e_2 T(\xi^+) = e_1 (T\xi)^- + e_2 (T\xi)^+$. -/
theorem e₁_smul_apply_vecMinus_add_e₂_smul_apply_vecPlus_eq {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    e₁ • T (embedVec (vecMinus ξ)) + e₂ • T (embedVec (vecPlus ξ)) =
      e₁ • embedVec (vecMinus (T ξ)) + e₂ • embedVec (vecPlus (T ξ)) := by
  rw [← T.map_smul, ← T.map_smul, ← T.map_add, ← vec_eq_e₁_smul_add_e₂_smul ξ,
    ← vec_eq_e₁_smul_add_e₂_smul (T ξ)]

/-- Scaled first-component identity $e_1 T(\xi^-) = e_1 (T\xi)^-$ for a bicomplex linear
transformation $T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$. -/
theorem e₁_smul_apply_embedVec_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    e₁ • T (embedVec (vecMinus ξ)) = e₁ • embedVec (vecMinus (T ξ)) := by
  rw [← map_smul, ← e₁_smul_vec, map_smul, e₁_smul_vec]

/-- Scaled second-component identity $e_2 T(\xi^+) = e_2 (T\xi)^+$ for a bicomplex linear
transformation $T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$. -/
theorem e₂_smul_apply_embedVec_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    e₂ • T (embedVec (vecPlus ξ)) = e₂ • embedVec (vecPlus (T ξ)) := by
  rw [← map_smul, ← e₂_smul_vec, map_smul, e₂_smul_vec]

/-- Evaluation of $T$ on $e_1 \xi^-$: $T(e_1 \xi^-) = e_1 (T\xi)^-$. -/
theorem apply_e₁_smul_embedVec_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    T (e₁ • embedVec (vecMinus ξ)) = e₁ • embedVec (vecMinus (T ξ)) := by
  rw [map_smul, e₁_smul_apply_embedVec_vecMinus]

/-- Evaluation of $T$ on $e_2 \xi^+$: $T(e_2 \xi^+) = e_2 (T\xi)^+$. -/
theorem apply_e₂_smul_embedVec_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    T (e₂ • embedVec (vecPlus ξ)) = e₂ • embedVec (vecPlus (T ξ)) := by
  rw [map_smul, e₂_smul_apply_embedVec_vecPlus]

/-- First Peirce component identity $T_1(\xi) = e_1 (T\xi)^-$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₁_vec_eq_e₁_smul_embedVec_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₁ T ξ = e₁ • embedVec (vecMinus (T ξ)) := by
  rw [peirceMap₁_apply, e₁_smul_vec]

/-- First Peirce component identity $T_1(\xi) = e_1 T(\xi^-)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₁_vec_eq_e₁_smul_apply_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₁ T ξ = e₁ • T (embedVec (vecMinus ξ)) := by
  rw [peirceMap₁_vec_eq_e₁_smul_embedVec_vecMinus, e₁_smul_apply_embedVec_vecMinus]

/-- First Peirce component identity $T_1(\xi) = T(e_1 \xi^-)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₁_vec_eq_apply_e₁_smul_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₁ T ξ = T (e₁ • embedVec (vecMinus ξ)) := by
  rw [peirceMap₁_vec_eq_e₁_smul_embedVec_vecMinus, apply_e₁_smul_embedVec_vecMinus]

/-- First Peirce component identity $T_1(\xi) = T_1(e_1 \xi^-)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₁_vec_eq_peirceMap₁_e₁_smul_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₁ T ξ = peirceMap₁ T (e₁ • embedVec (vecMinus ξ)) := by
  rw [peirceMap₁_apply T (e₁ • embedVec (vecMinus ξ)), apply_e₁_smul_embedVec_vecMinus,
    e₁_smul_e₁_smul, ← peirceMap₁_vec_eq_e₁_smul_embedVec_vecMinus]

/-- First Peirce component identity $T_1(\xi) = T_1(\xi^-)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₁_vec_eq_peirceMap₁_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₁ T ξ = peirceMap₁ T (embedVec (vecMinus ξ)) := by
  rw [peirceMap₁_apply T (embedVec (vecMinus ξ)), peirceMap₁_vec_eq_e₁_smul_apply_vecMinus]

/-- Second Peirce component identity $T_2(\xi) = e_2 (T\xi)^+$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₂_vec_eq_e₂_smul_embedVec_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₂ T ξ = e₂ • embedVec (vecPlus (T ξ)) := by
  rw [peirceMap₂_apply, e₂_smul_vec]

/-- Second Peirce component identity $T_2(\xi) = e_2 T(\xi^+)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₂_vec_eq_e₂_smul_apply_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₂ T ξ = e₂ • T (embedVec (vecPlus ξ)) := by
  rw [peirceMap₂_vec_eq_e₂_smul_embedVec_vecPlus, e₂_smul_apply_embedVec_vecPlus]

/-- Second Peirce component identity $T_2(\xi) = T(e_2 \xi^+)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₂_vec_eq_apply_e₂_smul_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₂ T ξ = T (e₂ • embedVec (vecPlus ξ)) := by
  rw [peirceMap₂_vec_eq_e₂_smul_embedVec_vecPlus, apply_e₂_smul_embedVec_vecPlus]

/-- Second Peirce component identity $T_2(\xi) = T_2(e_2 \xi^+)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₂_vec_eq_peirceMap₂_e₂_smul_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₂ T ξ = peirceMap₂ T (e₂ • embedVec (vecPlus ξ)) := by
  rw [peirceMap₂_apply T (e₂ • embedVec (vecPlus ξ)), apply_e₂_smul_embedVec_vecPlus,
    e₂_smul_e₂_smul, ← peirceMap₂_vec_eq_e₂_smul_embedVec_vecPlus]

/-- Second Peirce component identity $T_2(\xi) = T_2(\xi^+)$ on $\mathbb{C}_2^n$. -/
theorem peirceMap₂_vec_eq_peirceMap₂_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    peirceMap₂ T ξ = peirceMap₂ T (embedVec (vecPlus ξ)) := by
  rw [peirceMap₂_apply T (embedVec (vecPlus ξ)), peirceMap₂_vec_eq_e₂_smul_apply_vecPlus]

/-! ### 5. Projected component identities, unprojected counterexample, and invariance criterion -/

/-- Projected first-component identity $(T(\xi^-))^- = (T\xi)^-$ in $\mathbb{C}^m$ for any
bicomplex linear transformation $T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$. -/
theorem vecMinus_apply_embedVec_vecMinus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    vecMinus (T (embedVec (vecMinus ξ))) = vecMinus (T ξ) := by
  simpa using congr_arg vecMinus (e₁_smul_apply_embedVec_vecMinus T ξ)

/-- Projected second-component identity $(T(\xi^+))^+ = (T\xi)^+$ in $\mathbb{C}^m$ for any
bicomplex linear transformation $T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$. -/
theorem vecPlus_apply_embedVec_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex) :
    vecPlus (T (embedVec (vecPlus ξ))) = vecPlus (T ξ) := by
  simpa using congr_arg vecPlus (e₂_smul_apply_embedVec_vecPlus T ξ)

/-- Canonical $\mathbb{C}$-linear equivalence between bicomplex linear transformations
$\mathbb{C}_2^n \to \mathbb{C}_2^m$ and pairs of complex linear maps
$(\mathbb{C}^n \to \mathbb{C}^m) \times (\mathbb{C}^n \to \mathbb{C}^m)$. -/
noncomputable def bicomplexVecHomEquiv {m n : ℕ} :
    ((Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) ≃ₗ[ℂ]
      ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) where
  toFun T :=
    (vecMinus.toLinearMap.comp ((T.restrictScalars ℂ).comp embedVec.toLinearMap),
     vecPlus.toLinearMap.comp ((T.restrictScalars ℂ).comp embedVec.toLinearMap))
  invFun P :=
    { toFun ξ := e₁ • embedVec (P.1 (vecMinus ξ)) + e₂ • embedVec (P.2 (vecPlus ξ))
      map_add' ξ η := by simp only [map_add, smul_add]; abel
      map_smul' α ξ := by
        simp only [vecMinus_smul_bicomplex, vecPlus_smul_bicomplex, map_smul, RingHom.id_apply,
          smul_add]
        congr 1
        · rw [smul_comm e₁ α.idemMinus, ← smul_assoc, ← e₁_mul_eq_idemMinus_smul, mul_comm,
            mul_smul]
        · rw [smul_comm e₂ α.idemPlus, ← smul_assoc, ← e₂_mul_eq_idemPlus_smul, mul_comm,
            mul_smul] }
  left_inv T := LinearMap.ext fun ξ ↦ by
    change e₁ • embedVec (vecMinus (T (embedVec (vecMinus ξ)))) +
      e₂ • embedVec (vecPlus (T (embedVec (vecPlus ξ)))) = T ξ
    rw [vecMinus_apply_embedVec_vecMinus, vecPlus_apply_embedVec_vecPlus,
      ← vec_eq_e₁_smul_add_e₂_smul (T ξ)]
  right_inv P := by ext x i <;> simp
  map_add' T S := by ext x i <;> simp
  map_smul' z T := by ext x i <;> simp

lemma bicomplexVecHomEquiv_def {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) :
    bicomplexVecHomEquiv T =
      (vecMinus.toLinearMap.comp ((T.restrictScalars ℂ).comp embedVec.toLinearMap),
       vecPlus.toLinearMap.comp ((T.restrictScalars ℂ).comp embedVec.toLinearMap)) := rfl

@[simp] lemma bicomplexVecHomEquiv_apply_fst_apply {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (x : Fin n → ℂ) :
    (bicomplexVecHomEquiv T).1 x = vecMinus (T (embedVec x)) := rfl

@[simp] lemma bicomplexVecHomEquiv_apply_snd_apply {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (y : Fin n → ℂ) :
    (bicomplexVecHomEquiv T).2 y = vecPlus (T (embedVec y)) := rfl

@[simp] lemma bicomplexVecHomEquiv_symm_apply_apply {m n : ℕ}
    (P : ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)))
    (ξ : Fin n → Bicomplex) :
    bicomplexVecHomEquiv.symm P ξ =
      e₁ • embedVec (P.1 (vecMinus ξ)) + e₂ • embedVec (P.2 (vecPlus ξ)) := rfl

/-- Concrete one-dimensional bicomplex linear operator
$T = (e_1 + 2 e_2) \mathrm{id}_{\mathbb{C}_2^1}$ witnessing that $T(\xi^-)$ need not lie in
$\mathbb{C}_1^1$ and hence need not equal $(T\xi)^-$. -/
noncomputable def counterexampleRemark24Map :
    (Fin 1 → Bicomplex) →ₗ[Bicomplex] (Fin 1 → Bicomplex) :=
  (e₁ + (2 : ℂ) • e₂) • LinearMap.id

lemma counterexampleRemark24Map_def :
    counterexampleRemark24Map =
      ((e₁ + (2 : ℂ) • e₂) • LinearMap.id :
        (Fin 1 → Bicomplex) →ₗ[Bicomplex] (Fin 1 → Bicomplex)) := rfl

@[simp] lemma counterexampleRemark24Map_apply (ξ : Fin 1 → Bicomplex) :
    counterexampleRemark24Map ξ = (e₁ + (2 : ℂ) • e₂) • ξ := rfl

/-- At $\xi = 1 \in \mathbb{C}_2^1$, the bicomplex linear map
`Bicomplex.counterexampleRemark24Map` satisfies $T(\xi^-) = e_1 + 2 e_2 \neq 1 = (T\xi)^-$. -/
theorem counterexampleRemark24_ne :
    counterexampleRemark24Map (embedVec (vecMinus 1)) ≠
      embedVec (vecMinus (counterexampleRemark24Map 1)) := by
  intro h
  have hplus := congr_arg (fun η ↦ vecPlus η 0) h
  simp only [map_one, counterexampleRemark24Map_apply, vecPlus_smul_bicomplex, vecPlus_embedVec,
    vecMinus_smul_bicomplex, idemPlus_add, idemPlus_e₁, idemPlus_smul, idemPlus_e₂, mul_one,
    zero_add, idemMinus_add, idemMinus_e₁, idemMinus_smul, idemMinus_e₂, mul_zero, add_zero,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul] at hplus
  norm_num at hplus

/-- In every positive dimension $m, n > 0$, there exist a bicomplex linear transformation
$T \colon \mathbb{C}_2^n \to \mathbb{C}_2^m$ and a vector $\xi \in \mathbb{C}_2^n$ for which
$T(\xi^-) \neq (T\xi)^-$ in $\mathbb{C}_2^m$. -/
theorem exists_bicomplex_linearMap_apply_embedVec_vecMinus_ne {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ∃ (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) (ξ : Fin n → Bicomplex),
      T (embedVec (vecMinus ξ)) ≠ embedVec (vecMinus (T ξ)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex) :=
    { toFun ξ := fun _ ↦ (e₁ + (2 : ℂ) • e₂) * ξ j₀
      map_add' ξ η := funext fun _ ↦ mul_add _ (ξ j₀) (η j₀)
      map_smul' α ξ := funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨T, 1, fun h ↦ ?_⟩
  have hplus := congr_arg (fun η ↦ vecPlus η i₀) h
  have hLHS : vecPlus (T (embedVec (vecMinus 1))) i₀ = 2 := by simp [T]
  have hRHS : vecPlus (embedVec (vecMinus (T 1))) i₀ = 1 := by simp [T]
  rw [hLHS, hRHS] at hplus
  norm_num at hplus

/-- A bicomplex tuple $\eta \in \mathbb{C}_2^m$ belongs to the embedded complex subspace
$\mathbb{C}_1^m$ if and only if its two idempotent components coincide: $\eta^- = \eta^+$. -/
theorem mem_range_embedVec_iff {m : ℕ} {η : Fin m → Bicomplex} :
    η ∈ Set.range (embedVec (n := m)) ↔ vecMinus η = vecPlus η := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro h
    refine ⟨vecMinus η, ?_⟩
    conv_rhs => rw [vec_eq_e₁_smul_add_e₂_smul η]
    rw [← h, ← add_smul, e₁_add_e₂, one_smul]

/-- Exact characterization of when the unprojected identity $T(\xi^-) = (T\xi)^-$ holds for all
$\xi \in \mathbb{C}_2^n$: it holds if and only if $T$ maps the embedded complex subspace
$\mathbb{C}_1^n$ into $\mathbb{C}_1^m$. -/
theorem forall_apply_embedVec_vecMinus_eq_iff {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) :
    (∀ ξ : Fin n → Bicomplex, T (embedVec (vecMinus ξ)) = embedVec (vecMinus (T ξ))) ↔
      ∀ x : Fin n → ℂ, T (embedVec x) ∈ Set.range embedVec := by
  constructor
  · intro h x
    exact ⟨vecMinus (T (embedVec x)), by simpa using (h (embedVec x)).symm⟩
  · intro h ξ
    rcases h (vecMinus ξ) with ⟨y, hy⟩
    have hy_eq : y = vecMinus (T ξ) := by
      calc
        y = vecMinus (embedVec y) := (vecMinus_embedVec y).symm
        _ = vecMinus (T (embedVec (vecMinus ξ))) := by rw [hy]
        _ = vecMinus (T ξ) := vecMinus_apply_embedVec_vecMinus T ξ
    rw [← hy, hy_eq]

/-- Equivalent componentwise criterion: $T(\xi^-) = (T\xi)^-$ holds for all $\xi \in
\mathbb{C}_2^n$ if and only if $(T x)^- = (T x)^+$ for every complex vector $x \in
\mathbb{C}^n$. -/
theorem forall_apply_embedVec_vecMinus_eq_iff_vecMinus_eq_vecPlus {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) :
    (∀ ξ : Fin n → Bicomplex, T (embedVec (vecMinus ξ)) = embedVec (vecMinus (T ξ))) ↔
      ∀ x : Fin n → ℂ, vecMinus (T (embedVec x)) = vecPlus (T (embedVec x)) := by
  simp_rw [forall_apply_embedVec_vecMinus_eq_iff, mem_range_embedVec_iff]

/-- Symmetric characterization of when the unprojected second-component identity
$T(\xi^+) = (T\xi)^+$ holds for all $\xi \in \mathbb{C}_2^n$. -/
theorem forall_apply_embedVec_vecPlus_eq_iff {m n : ℕ}
    (T : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) :
    (∀ ξ : Fin n → Bicomplex, T (embedVec (vecPlus ξ)) = embedVec (vecPlus (T ξ))) ↔
      ∀ x : Fin n → ℂ, T (embedVec x) ∈ Set.range embedVec := by
  constructor
  · intro h x
    exact ⟨vecPlus (T (embedVec x)), by simpa using (h (embedVec x)).symm⟩
  · intro h ξ
    rcases h (vecPlus ξ) with ⟨y, hy⟩
    have hy_eq : y = vecPlus (T ξ) := by
      calc
        y = vecPlus (embedVec y) := (vecPlus_embedVec y).symm
        _ = vecPlus (T (embedVec (vecPlus ξ))) := by rw [hy]
        _ = vecPlus (T ξ) := vecPlus_apply_embedVec_vecPlus T ξ
    rw [← hy, hy_eq]

end CoordinateSpace

end Bicomplex

end Papers.arxiv_2312_00361
