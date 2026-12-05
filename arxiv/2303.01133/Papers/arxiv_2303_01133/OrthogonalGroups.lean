module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.Defs
public import Papers.arxiv_2303_01133.General
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Unacceptability of Odd and Even Orthogonal Groups

This module formalizes the orthogonal-group results of Section 6 (`symp.tex:73-195`) of
`arXiv:2303.01133`, together with the isomorphism between the quadratic-form orthogonal groups and
the symmetric bilinear-form matrix groups (`conju.tex:35-43`) when `char K ≠ 2`.

All results are proved under standard Lean axioms. The quadratic-form formulations work in every
prime characteristic `p > 0` (including `p = 2`).

## Main declarations

- `isAcceptable_oddOrthogonal_of_succ`: inductive descent from `O(2(m+1)+1, K)` to `O(2m+1, K)`.
- `not_isAcceptable_oddOrthogonal_two`: `O(5, K)` is not acceptable.
- `not_isAcceptable_oddOrthogonal`: for `2 ≤ m`, `O(2m + 1, K)` is not acceptable.
- `isAcceptable_evenOrthogonal_of_succ`: inductive descent from `O(2(m+1), K)` to `O(2m, K)`.
- `not_isAcceptable_evenOrthogonal_two`: `O(4, K)` is not acceptable.
- `not_isAcceptable_evenOrthogonal`: for `2 ≤ m`, `O(2m, K)` is not acceptable.
- `evenOrthogonalGroupEquivMatrix`, `oddOrthogonalGroupEquivMatrix`: group isomorphisms between
  the quadratic-form orthogonal groups and the bilinear-form matrix groups when `(2 : K) ≠ 0`.
- `not_isAcceptable_evenOrthogonalMatrix`, `not_isAcceptable_oddOrthogonalMatrix`: matrix-group
  unacceptability corollaries when `p ≠ 2`.

## Source correspondence

- `symp.tex:73-90` (`prop:orthogonal-induction`): `isAcceptable_oddOrthogonal_of_succ`.
- `symp.tex:91-125` (`prop:Ortho5-not-acceptable`): `not_isAcceptable_oddOrthogonal_two`.
- `symp.tex:126-131` (`thm:OddOrth-not-acceptable`): `not_isAcceptable_oddOrthogonal`.
- `symp.tex:132-157` (`prop:induction-orthogonal`): `isAcceptable_evenOrthogonal_of_succ`.
- `symp.tex:158-188` (`prop:orth+4-not-accp`): `not_isAcceptable_evenOrthogonal_two`.
- `symp.tex:189-194` (`thm:Orth-odd-not-acc`): `not_isAcceptable_evenOrthogonal`.
- `conju.tex:35-43`: `evenOrthogonalGroupEquivMatrix`, `oddOrthogonalGroupEquivMatrix`.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

universe u

section SharedHelpers

private def glToLinearEquiv {K : Type u} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K))
    (Matrix.toLin' ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (by
      rw [← Matrix.toLin'_mul]
      have h : (g : Matrix (Fin n) (Fin n) K) *
          ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
        change ((g * g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
        simp
      rw [h, Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul]
      have h : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (g : Matrix (Fin n) (Fin n) K) = 1 := by
        change ((g⁻¹ * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
        simp
      rw [h, Matrix.toLin'_one])

private theorem glToLinearEquiv_apply {K : Type u} [Field K] {n : ℕ} (g : GL (Fin n) K)
    (v : Fin n → K) :
    glToLinearEquiv g v = (g : Matrix (Fin n) (Fin n) K) *ᵥ v :=
  rfl

private theorem orthogonalToGeneralLinear_glToLinearEquiv {K : Type u} [Field K] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (g : GL (Fin n) K)
    (hg : glToLinearEquiv g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    QuadraticMap.orthogonalToGeneralLinear Q ⟨glToLinearEquiv g, hg⟩ = g := by
  apply Units.ext
  rw [QuadraticMap.coe_orthogonalToGeneralLinear]
  change LinearMap.toMatrix' (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)) =
    (g : Matrix (Fin n) (Fin n) K)
  exact LinearMap.toMatrix'_toLin' _

private theorem orthogonalToGeneralLinear_mulVec {K : Type u} [Field K] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (g : TauCeti.QuadraticMap.orthogonalGroup Q)
    (v : Fin n → K) :
    ((QuadraticMap.orthogonalToGeneralLinear Q g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ v =
      (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) v := by
  rw [QuadraticMap.coe_orthogonalToGeneralLinear]
  change Matrix.toLin' (LinearMap.toMatrix' (g : (Fin n → K) ≃ₗ[K] (Fin n → K)).toLinearMap) v = _
  rw [Matrix.toLin'_toMatrix']
  rfl

private def splitEquiv {K : Type u} [Field K] (N : ℕ) :
    (Fin (N + 2) → K) ≃ₗ[K] K × (Fin N → K) × K where
  toFun v := (v 0, fun k ↦ v ⟨k.1 + 1, by omega⟩, v ⟨N + 1, by omega⟩)
  invFun t i :=
    if h0 : i.1 = 0 then t.1
    else if h1 : i.1 = N + 1 then t.2.2
    else t.2.1 ⟨i.1 - 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext i
    dsimp only
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
      exact congrArg v (Fin.ext h0.symm)
    · by_cases h1 : i.1 = N + 1
      · simp only [h1, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · simp only [h0, h1, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv t := by
    rcases t with ⟨x, w, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext k
      have h1 : k.1 + 1 ≠ 0 := by omega
      have h2 : k.1 + 1 ≠ N + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by simp))
    · simp

private def diagProd {K : Type u} [Field K] {N : ℕ}
    (μ : Kˣ) (B : (Fin N → K) ≃ₗ[K] (Fin N → K)) :
    (K × (Fin N → K) × K) ≃ₗ[K] (K × (Fin N → K) × K) where
  toFun t := ((μ : K) * t.1, B t.2.1, ((μ⁻¹ : Kˣ) : K) * t.2.2)
  invFun t := (((μ⁻¹ : Kˣ) : K) * t.1, B.symm t.2.1, (μ : K) * t.2.2)
  map_add' t₁ t₂ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_add, map_add]
  map_smul' c t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_eq_mul, map_smul] <;> ring
  left_inv t := by
    rcases t with ⟨x, w, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  right_inv t := by
    rcases t with ⟨x, w, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

private def embedSplit {K : Type u} [Field K] {N : ℕ}
    (μ : Kˣ) (B : (Fin N → K) ≃ₗ[K] (Fin N → K)) :
    (Fin (N + 2) → K) ≃ₗ[K] (Fin (N + 2) → K) :=
  (splitEquiv N).trans ((diagProd μ B).trans (splitEquiv N).symm)

private theorem embedSplit_one {K : Type u} [Field K] {N : ℕ} :
    embedSplit (K := K) (N := N) 1 1 = 1 := by
  ext v i
  change ((splitEquiv N).symm (diagProd 1 1 (splitEquiv N v))) i = v i
  have hdiag : diagProd (1 : Kˣ) (1 : (Fin N → K) ≃ₗ[K] (Fin N → K)) (splitEquiv N v) =
      splitEquiv N v := by
    rcases splitEquiv N v with ⟨x, w, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [diagProd]
  rw [hdiag, LinearEquiv.symm_apply_apply]

private theorem embedSplit_mul {K : Type u} [Field K] {N : ℕ}
    (μ₁ μ₂ : Kˣ) (B₁ B₂ : (Fin N → K) ≃ₗ[K] (Fin N → K)) :
    embedSplit (μ₁ * μ₂) (B₁ * B₂) = embedSplit μ₁ B₁ * embedSplit μ₂ B₂ := by
  ext v i
  change ((splitEquiv N).symm (diagProd (μ₁ * μ₂) (B₁ * B₂) (splitEquiv N v))) i =
    ((splitEquiv N).symm (diagProd μ₁ B₁
      (splitEquiv N ((splitEquiv N).symm (diagProd μ₂ B₂ (splitEquiv N v)))))) i
  rw [LinearEquiv.apply_symm_apply]
  refine congrArg (fun t ↦ (splitEquiv N).symm t i) ?_
  rcases splitEquiv N v with ⟨x, w, y⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [diagProd, mul_assoc]
  · simp [diagProd]
  · simp [diagProd, mul_comm, mul_left_comm]

private theorem embedSplit_pow {K : Type u} [Field K] {N : ℕ} (u : Kˣ) (k : ℕ) :
    embedSplit (N := N) (u ^ k) 1 = (embedSplit (N := N) u 1) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, embedSplit_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, ← embedSplit_mul, mul_one]

private theorem commute_diagProd_structure {K : Type u} [Field K] {N : ℕ}
    {u : Kˣ} (hu1 : (u : K) ≠ 1) (hu_inv1 : ((u⁻¹ : Kˣ) : K) ≠ 1)
    (hu_ne_inv : (u : K) ≠ ((u⁻¹ : Kˣ) : K))
    (L : (K × (Fin N → K) × K) →ₗ[K] (K × (Fin N → K) × K))
    (hcomm : ∀ t, diagProd u 1 (L t) = L (diagProd u 1 t)) :
    ∃ (μ ν : K) (B : (Fin N → K) →ₗ[K] (Fin N → K)),
      ∀ x w y, L (x, w, y) = (μ * x, B w, ν * y) := by
  have h100 : (L (1, 0, 0)).2.1 = 0 ∧ (L (1, 0, 0)).2.2 = 0 := by
    have h := hcomm (1, 0, 0)
    have hrhs : diagProd u (1 : (Fin N → K) ≃ₗ[K] (Fin N → K)) (1, 0, 0) =
        (u : K) • ((1 : K), (0 : Fin N → K), (0 : K)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [diagProd]
    rw [hrhs, map_smul] at h
    have hm : (L (1, 0, 0)).2.1 = (u : K) • (L (1, 0, 0)).2.1 := by
      simpa [diagProd] using congrArg (fun t ↦ t.2.1) h
    have hz : ((u⁻¹ : Kˣ) : K) * (L (1, 0, 0)).2.2 = (u : K) * (L (1, 0, 0)).2.2 := by
      simpa [diagProd, smul_eq_mul] using congrArg (fun t ↦ t.2.2) h
    constructor
    · have hsub : ((1 : K) - (u : K)) • (L (1, 0, 0)).2.1 = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hm
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1.symm)
    · have hsub : (((u⁻¹ : Kˣ) : K) - (u : K)) * (L (1, 0, 0)).2.2 = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact hz
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne_inv.symm)
  have h001 : (L (0, 0, 1)).1 = 0 ∧ (L (0, 0, 1)).2.1 = 0 := by
    have h := hcomm (0, 0, 1)
    have hrhs : diagProd u (1 : (Fin N → K) ≃ₗ[K] (Fin N → K)) (0, 0, 1) =
        ((u⁻¹ : Kˣ) : K) • ((0 : K), (0 : Fin N → K), (1 : K)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [diagProd]
    rw [hrhs, map_smul] at h
    have hx : (u : K) * (L (0, 0, 1)).1 = ((u⁻¹ : Kˣ) : K) * (L (0, 0, 1)).1 := by
      simpa [diagProd, smul_eq_mul] using congrArg Prod.fst h
    have hm : (L (0, 0, 1)).2.1 = ((u⁻¹ : Kˣ) : K) • (L (0, 0, 1)).2.1 := by
      simpa [diagProd] using congrArg (fun t ↦ t.2.1) h
    constructor
    · have hsub : ((u : K) - ((u⁻¹ : Kˣ) : K)) * (L (0, 0, 1)).1 = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact hx
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne_inv)
    · have hsub : ((1 : K) - ((u⁻¹ : Kˣ) : K)) • (L (0, 0, 1)).2.1 = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hm
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_inv1.symm)
  have h0w0 : ∀ w : Fin N → K, (L (0, w, 0)).1 = 0 ∧ (L (0, w, 0)).2.2 = 0 := by
    intro w
    have h := hcomm (0, w, 0)
    have hrhs : diagProd u (1 : (Fin N → K) ≃ₗ[K] (Fin N → K)) (0, w, 0) = (0, w, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [diagProd]
    rw [hrhs] at h
    have hx : (u : K) * (L (0, w, 0)).1 = (L (0, w, 0)).1 := by
      simpa [diagProd] using congrArg Prod.fst h
    have hz : ((u⁻¹ : Kˣ) : K) * (L (0, w, 0)).2.2 = (L (0, w, 0)).2.2 := by
      simpa [diagProd] using congrArg (fun t ↦ t.2.2) h
    constructor
    · have hsub : ((u : K) - 1) * (L (0, w, 0)).1 = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hx
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1)
    · have hsub : (((u⁻¹ : Kˣ) : K) - 1) * (L (0, w, 0)).2.2 = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hz
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_inv1)
  let B : (Fin N → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun w ↦ (L (0, w, 0)).2.1
      map_add' := fun w₁ w₂ ↦ by
        have : ((0 : K), w₁ + w₂, (0 : K)) = (0, w₁, 0) + (0, w₂, 0) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        rw [this, map_add]
        rfl
      map_smul' := fun c w ↦ by
        have : ((0 : K), c • w, (0 : K)) = c • ((0 : K), w, (0 : K)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        rw [this, map_smul]
        rfl }
  refine ⟨(L (1, 0, 0)).1, (L (0, 0, 1)).2.2, B, fun x w y ↦ ?_⟩
  have hdecomp : (x, w, y) =
      x • ((1 : K), (0 : Fin N → K), (0 : K)) + (0, w, 0) +
        y • ((0 : K), (0 : Fin N → K), (1 : K)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [h0w0 w, h001.1, mul_comm]
  · simp [B, h100.1, h001.2]
  · simp [h100.2, h0w0 w, mul_comm]

private theorem isAcceptable_orthogonal_of_hyperbolicSplit
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {N : ℕ} (Q_small : QuadraticForm K (Fin N → K))
    (Q_big : QuadraticForm K (Fin (N + 2) → K))
    (hQ : ∀ v : Fin (N + 2) → K,
      Q_big v = v 0 * v ⟨N + 1, by omega⟩ + Q_small (fun k ↦ v ⟨k.1 + 1, by omega⟩))
    (hacc : IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup Q_big)) :
    IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup Q_small) := by
  obtain ⟨u, hu_fin, hu_sq⟩ := exists_isOfFinOrder_pow_ne_one K (m := 2) (by omega)
  have hu1 : (u : K) ≠ 1 := by
    intro h
    have hu_eq : u = 1 := Units.ext h
    exact hu_sq (by simp [hu_eq])
  have hu_inv1 : ((u⁻¹ : Kˣ) : K) ≠ 1 := by
    intro h
    have hu_eq : u⁻¹ = 1 := Units.ext h
    exact hu1 (by rw [inv_eq_one.mp hu_eq]; rfl)
  have hu_ne_inv : (u : K) ≠ ((u⁻¹ : Kˣ) : K) := by
    intro h
    have hu_eq : u = u⁻¹ := Units.ext h
    exact hu_sq (by rw [sq]; conv_rhs => rw [← mul_inv_cancel u]; rw [← hu_eq])
  have hQ_symm : ∀ t : K × (Fin N → K) × K,
      Q_big ((splitEquiv N).symm t) = t.1 * t.2.2 + Q_small t.2.1 := by
    intro ⟨x, w, y⟩
    rw [hQ]
    have h0 : ((splitEquiv N).symm (x, w, y)) 0 = x := by simp [splitEquiv]
    have h1 : ((splitEquiv N).symm (x, w, y)) ⟨N + 1, by omega⟩ = y := by
      simp [splitEquiv]
    have hm : (fun k : Fin N ↦ ((splitEquiv N).symm (x, w, y)) ⟨k.1 + 1, by omega⟩) = w := by
      funext k
      have hk1 : k.1 + 1 ≠ 0 := by omega
      have hk2 : k.1 + 1 ≠ N + 1 := by omega
      simp only [splitEquiv, LinearEquiv.coe_symm_mk, hk1, hk2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by simp))
    rw [h0, h1, hm]
  have hembed_mem : ∀ (μ : Kˣ) (B : TauCeti.QuadraticMap.orthogonalGroup Q_small),
      embedSplit μ B.1 ∈ TauCeti.QuadraticMap.orthogonalGroup Q_big := by
    intro μ B
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro v
    set t := splitEquiv N v
    have hv : v = (splitEquiv N).symm t := ((splitEquiv N).symm_apply_apply v).symm
    have hact : embedSplit μ B.1 v = (splitEquiv N).symm (diagProd μ B.1 t) := rfl
    rw [hact, hQ_symm]
    conv_rhs => rw [hv, hQ_symm]
    have hB : Q_small (B.1 t.2.1) = Q_small t.2.1 :=
      TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup B.2 t.2.1
    simp only [diagProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hB]
    congr 1
    calc
      (μ : K) * t.1 * (((μ⁻¹ : Kˣ) : K) * t.2.2) =
          ((μ : K) * ((μ⁻¹ : Kˣ) : K)) * (t.1 * t.2.2) := by ring
      _ = t.1 * t.2.2 := by simp
  let a : TauCeti.QuadraticMap.orthogonalGroup Q_big :=
    ⟨embedSplit u 1, hembed_mem u 1⟩
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    change (embedSplit (N := N) u 1) ^ n = 1
    rw [← embedSplit_pow, hun, embedSplit_one]
  have hcent_acc :
      IsAcceptable
        (Subgroup.centralizer ({a} : Set (TauCeti.QuadraticMap.orthogonalGroup Q_big))) :=
    isAcceptable_centralizer_of_isOfFinOrder hacc ha_fin
  let toCent :
      Kˣ × TauCeti.QuadraticMap.orthogonalGroup Q_small →*
        Subgroup.centralizer ({a} : Set (TauCeti.QuadraticMap.orthogonalGroup Q_big)) :=
    { toFun := fun p ↦
        ⟨⟨embedSplit p.1 p.2.1, hembed_mem p.1 p.2⟩, by
          rw [Subgroup.mem_centralizer_iff]
          rintro x rfl
          apply Subtype.ext
          change embedSplit u 1 * embedSplit p.1 p.2.1 =
            embedSplit p.1 p.2.1 * embedSplit u 1
          rw [← embedSplit_mul, ← embedSplit_mul, mul_comm u p.1, one_mul, mul_one]⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        exact embedSplit_one
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact embedSplit_mul p.1 q.1 p.2.1 q.2.1 }
  have hbij : Function.Bijective toCent := by
    constructor
    · intro p₁ p₂ h
      have heq : embedSplit p₁.1 p₁.2.1 = embedSplit p₂.1 p₂.2.1 :=
        congrArg (fun z ↦ z.1.1) h
      have hdiag : ∀ t, diagProd p₁.1 p₁.2.1 t = diagProd p₂.1 p₂.2.1 t := by
        intro t
        have hv := congrArg (fun e ↦ splitEquiv N (e ((splitEquiv N).symm t))) heq
        simpa [embedSplit] using hv
      have hμ : p₁.1 = p₂.1 := by
        apply Units.ext
        have h1 := congrArg Prod.fst (hdiag (1, 0, 0))
        simpa [diagProd] using h1
      have hB : p₁.2 = p₂.2 := by
        apply Subtype.ext
        ext w i
        have h2 := congrArg (fun t ↦ t.2.1 i) (hdiag (0, w, 0))
        simpa [diagProd] using h2
      exact Prod.ext hμ hB
    · intro g
      let f : (K × (Fin N → K) × K) ≃ₗ[K] (K × (Fin N → K) × K) :=
        (splitEquiv N).symm.trans (g.1.1.trans (splitEquiv N))
      have hcomm_a : a * g.1 = g.1 * a := g.2 a rfl
      have hcomm_f : ∀ t, diagProd u 1 (f t) = f (diagProd u 1 t) := by
        intro t
        have h1 : (a.1 * g.1.1) ((splitEquiv N).symm t) =
            (g.1.1 * a.1) ((splitEquiv N).symm t) :=
          congrArg (fun x ↦ x.1 ((splitEquiv N).symm t)) hcomm_a
        have h2 := congrArg (splitEquiv N) h1
        simpa [f, a, embedSplit, mul_apply_eq_comp] using h2
      have hcomm_fsymm : ∀ t, diagProd u 1 (f.symm t) = f.symm (diagProd u 1 t) := by
        intro t
        apply f.injective
        rw [LinearEquiv.apply_symm_apply, ← hcomm_f (f.symm t), LinearEquiv.apply_symm_apply]
      obtain ⟨μ, ν, B, hB⟩ :=
        commute_diagProd_structure hu1 hu_inv1 hu_ne_inv f.toLinearMap hcomm_f
      obtain ⟨μ', ν', B', hB'⟩ :=
        commute_diagProd_structure hu1 hu_inv1 hu_ne_inv f.symm.toLinearMap hcomm_fsymm
      have hB_left : ∀ w, B' (B w) = w := by
        intro w
        have h1 := congrArg (fun t ↦ t.2.1) (f.symm_apply_apply (0, w, 0))
        have hf0 : f (0, w, 0) = (0, B w, 0) := by simpa using hB 0 w 0
        have hfs : f.symm (0, B w, 0) = (0, B' (B w), 0) := by simpa using hB' 0 (B w) 0
        rw [hf0, hfs] at h1
        exact h1
      have hB_right : ∀ w, B (B' w) = w := by
        intro w
        have h1 := congrArg (fun t ↦ t.2.1) (f.apply_symm_apply (0, w, 0))
        have hfs : f.symm (0, w, 0) = (0, B' w, 0) := by simpa using hB' 0 w 0
        have hf0 : f (0, B' w, 0) = (0, B (B' w), 0) := by simpa using hB 0 (B' w) 0
        rw [hfs, hf0] at h1
        exact h1
      let B_equiv : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
        LinearEquiv.ofLinearMap B B' (LinearMap.ext hB_right) (LinearMap.ext hB_left)
      have hf_orth : ∀ t, Q_big ((splitEquiv N).symm (f t)) = Q_big ((splitEquiv N).symm t) := by
        intro t
        have h1 : (splitEquiv N).symm (f t) = g.1.1 ((splitEquiv N).symm t) := by
          simp [f]
        rw [h1]
        exact TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.1.2 _
      have hμν : μ * ν = 1 := by
        have h1 := hf_orth (1, 0, 1)
        have hf1 : f (1, 0, 1) = (μ, 0, ν) := by simpa [map_zero] using hB 1 0 1
        rw [hf1, hQ_symm, hQ_symm] at h1
        simpa using add_right_cancel h1
      have hμ0 : μ ≠ 0 := left_ne_zero_of_mul_eq_one hμν
      let μ_u : Kˣ := Units.mk0 μ hμ0
      have hν_eq : ν = ((μ_u⁻¹ : Kˣ) : K) := by
        apply mul_left_cancel₀ hμ0
        change μ * ν = (μ_u : K) * ((μ_u⁻¹ : Kˣ) : K)
        rw [hμν]
        simp
      have hB_mem : B_equiv ∈ TauCeti.QuadraticMap.orthogonalGroup Q_small := by
        rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
        intro w
        have h1 := hf_orth (0, w, 0)
        have hf0 : f (0, w, 0) = (0, B w, 0) := by simpa using hB 0 w 0
        rw [hf0, hQ_symm, hQ_symm] at h1
        simpa [B_equiv] using h1
      refine ⟨(μ_u, ⟨B_equiv, hB_mem⟩), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      ext v i
      have hft : f (splitEquiv N v) = diagProd μ_u B_equiv (splitEquiv N v) := by
        rcases splitEquiv N v with ⟨x, w, y⟩
        have := hB x w y
        simpa [diagProd, μ_u, hν_eq, B_equiv] using this
      have hv_eq : g.1.1 v = (splitEquiv N).symm (f (splitEquiv N v)) := by
        simp [f]
      rw [hv_eq, hft]
      rfl
  let Ψ : Kˣ × TauCeti.QuadraticMap.orthogonalGroup Q_small ≃*
      Subgroup.centralizer ({a} : Set (TauCeti.QuadraticMap.orthogonalGroup Q_big)) :=
    MulEquiv.ofBijective toCent hbij
  have hprod : IsAcceptable (Kˣ × TauCeti.QuadraticMap.orthogonalGroup Q_small) :=
    (isAcceptable_iff_of_mulEquiv Ψ).mpr hcent_acc
  exact (isAcceptable_prod_iff.mp hprod).2

private theorem not_isAcceptable_orthogonalGroup_of_sq_zero
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (Q : QuadraticForm K (Fin n → K))
    (N : Matrix (Fin n) (Fin n) K) (hN0 : N ≠ 0) (hN2 : N * N = 0)
    (hN_orth : ∀ c : K, ∀ v : Fin n → K, Q ((1 + c • N) *ᵥ v) = Q v)
    (hP : ∀ c₁ c₂ : K, c₁ ≠ 0 → c₂ ≠ 0 →
      ∃ P : GL (Fin n) K,
        (∀ v : Fin n → K, Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v) ∧
        (P : Matrix (Fin n) (Fin n) K) * (1 + c₁ • N) *
          ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + c₂ • N) :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup Q) := by
  let φ := QuadraticMap.orthogonalToGeneralLinear Q
  let e : TauCeti.QuadraticMap.orthogonalGroup Q ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ QuadraticMap.orthogonalToGeneralLinear_injective Q (congrArg Subtype.val h),
       φ.rangeRestrict_surjective⟩
  rw [isAcceptable_iff_of_mulEquiv e]
  obtain ⟨b, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K
  have hmem_range : ∀ g : GL (Fin n) K,
      (∀ v : Fin n → K, Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v) →
      g ∈ φ.range := by
    intro g hg
    have hgl : glToLinearEquiv g ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
      rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
      intro v
      exact hg v
    exact ⟨⟨glToLinearEquiv g, hgl⟩, orthogonalToGeneralLinear_glToLinearEquiv Q g hgl⟩
  let unitAdd : K → GL (Fin n) K := fun c ↦
    { val := 1 + c • N
      inv := 1 - c • N
      val_inv := by
        simp only [mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hN2, smul_zero, add_zero, add_sub_cancel_right]
      inv_val := by
        simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hN2, smul_zero, sub_zero, sub_add_cancel] }
  refine not_isAcceptable_subgroup_gl_of_sq_zero φ.range N hN0 hN2 1 b hlin hsq ?_ ?_
  · intro c _
    have hmem : unitAdd c ∈ φ.range := hmem_range (unitAdd c) (hN_orth c)
    exact ⟨⟨unitAdd c, hmem⟩, rfl⟩
  · intro c₁ c₂ _ _ hc₁ hc₂ g₁ g₂ hg₁ hg₂
    obtain ⟨P, hP_orth, hP_conj⟩ := hP c₁ c₂ hc₁ hc₂
    have hP_mem : P ∈ φ.range := hmem_range P hP_orth
    rw [isConj_iff]
    refine ⟨⟨P, hP_mem⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (P : Matrix (Fin n) (Fin n) K) * ((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    rw [hg₁, hg₂, hP_conj]

private theorem two_ne_zero_of_charP_ne_two {K : Type u} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have h2' : ((2 : ℕ) : K) = 0 := by simpa using h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2'
  have hp_eq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one
  exact hp2 hp_eq

end SharedHelpers

section OddOrthogonal

/-- Inductive descent for odd orthogonal groups: if `O(2(m + 1) + 1, K)` is acceptable over an
algebraically closed field `K` of prime characteristic, then so is `O(2m + 1, K)`. -/
theorem isAcceptable_oddOrthogonal_of_succ
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : K) (m : ℕ)
    (h : IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K (m + 1) α))) :
    IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K m α)) := by
  refine isAcceptable_orthogonal_of_hyperbolicSplit
    (stdOddQuadraticForm K m α) (stdOddQuadraticForm K (m + 1) α) ?_ h
  intro v
  rw [stdOddQuadraticForm_apply, stdOddQuadraticForm_apply, Fin.sum_univ_succ]
  have h0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
  have hlast : (⟨2 * (m + 1) - (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
      ⟨2 * m + 1 + 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  have hmid : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
      ⟨(⟨m, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := rfl
  rw [h0, hlast, hmid, add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : (⟨j.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) = ⟨j.1 + 1, by omega⟩ := rfl
  have hj2 : (⟨2 * (m + 1) - j.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
      ⟨(2 * m - j.1) + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [hj1, hj2]

/-- The five-dimensional orthogonal group `O(5, K)` over an algebraically closed field `K` of
prime characteristic is not acceptable. -/
theorem not_isAcceptable_oddOrthogonal_two
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (α : K) :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K 2 α)) := by
  let N : Matrix (Fin 5) (Fin 5) K :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if i = 3 ∧ j = 4 then -1
      else 0
  have hN0 : N ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [N] at h01
  have hN2 : N * N = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [N]
  have hQ5 : ∀ v : Fin 5 → K,
      stdOddQuadraticForm K 2 α v = v 0 * v 4 + v 1 * v 3 + α * v 2 * v 2 := by
    intro v
    rw [stdOddQuadraticForm_apply, Fin.sum_univ_two]
    rfl
  refine not_isAcceptable_orthogonalGroup_of_sq_zero (stdOddQuadraticForm K 2 α) N hN0 hN2 ?_ ?_
  · intro c v
    rw [hQ5, hQ5]
    have h0 : ((1 + c • N) *ᵥ v) 0 = v 0 + c * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N]
    have h1 : ((1 + c • N) *ᵥ v) 1 = v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N]
    have h2 : ((1 + c • N) *ᵥ v) 2 = v 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N]
    have h3 : ((1 + c • N) *ᵥ v) 3 = v 3 - c * v 4 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N, sub_eq_add_neg]
    have h4 : ((1 + c • N) *ᵥ v) 4 = v 4 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, N]
    rw [h0, h1, h2, h3, h4]
    ring
  · intro c₁ c₂ hc₁ hc₂
    let t : K := c₂ / c₁
    have ht : t ≠ 0 := div_ne_zero hc₂ hc₁
    let d : Fin 5 → K := ![t, 1, 1, 1, t⁻¹]
    let dInv : Fin 5 → K := ![t⁻¹, 1, 1, 1, t]
    let Pmat : Matrix (Fin 5) (Fin 5) K := Matrix.diagonal d
    let Pinv : Matrix (Fin 5) (Fin 5) K := Matrix.diagonal dInv
    have hP_val_inv : Pmat * Pinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 5 ↦ d i * dInv i) = fun _ ↦ 1 := by
        funext i
        fin_cases i <;> simp [d, dInv, ht]
      rw [h1, Matrix.diagonal_one]
    have hP_inv_val : Pinv * Pmat = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 5 ↦ dInv i * d i) = fun _ ↦ 1 := by
        funext i
        fin_cases i <;> simp [d, dInv, ht]
      rw [h1, Matrix.diagonal_one]
    let P : GL (Fin 5) K :=
      { val := Pmat
        inv := Pinv
        val_inv := hP_val_inv
        inv_val := hP_inv_val }
    refine ⟨P, ?_, ?_⟩
    · intro v
      rw [hQ5, hQ5]
      have h0 : (Pmat *ᵥ v) 0 = t * v 0 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h1 : (Pmat *ᵥ v) 1 = v 1 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h2 : (Pmat *ᵥ v) 2 = v 2 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h3 : (Pmat *ᵥ v) 3 = v 3 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h4 : (Pmat *ᵥ v) 4 = t⁻¹ * v 4 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      change (Pmat *ᵥ v) 0 * (Pmat *ᵥ v) 4 + (Pmat *ᵥ v) 1 * (Pmat *ᵥ v) 3 +
          α * (Pmat *ᵥ v) 2 * (Pmat *ᵥ v) 2 = v 0 * v 4 + v 1 * v 3 + α * v 2 * v 2
      rw [h0, h1, h2, h3, h4]
      field_simp [ht]
    · change Pmat * (1 + c₁ • N) * Pinv = 1 + c₂ • N
      have hPNP : Pmat * N * Pinv = t • N := by
        ext i j
        simp only [Pmat, Pinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
          smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp [N, d, dInv]
      calc
        Pmat * (1 + c₁ • N) * Pinv = Pmat * Pinv + c₁ • (Pmat * N * Pinv) := by
          simp [mul_add, add_mul]
        _ = 1 + (c₁ * t) • N := by rw [hP_val_inv, hPNP, smul_smul]
        _ = 1 + c₂ • N := by
          congr 2
          simp only [t]
          exact mul_div_cancel₀ c₂ hc₁

/-- For every `m ≥ 2`, the odd orthogonal group `O(2m + 1, K)` over an algebraically closed field
`K` of prime characteristic is not acceptable. -/
theorem not_isAcceptable_oddOrthogonal
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (α : K) {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K m α)) := by
  refine Nat.le_induction ?_ ?_ m hm
  · exact not_isAcceptable_oddOrthogonal_two α
  · intro k _ ih hsucc
    exact ih (isAcceptable_oddOrthogonal_of_succ α k hsucc)

end OddOrthogonal

section EvenOrthogonal

/-- Inductive descent for even orthogonal groups: if `O(2(m + 1), K)` is acceptable over an
algebraically closed field `K` of prime characteristic, then so is `O(2m, K)`. -/
theorem isAcceptable_evenOrthogonal_of_succ
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (m : ℕ)
    (h : IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K (m + 1)))) :
    IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K m)) := by
  refine isAcceptable_orthogonal_of_hyperbolicSplit
    (stdEvenQuadraticForm K m) (stdEvenQuadraticForm K (m + 1)) ?_ h
  intro v
  rw [stdEvenQuadraticForm_apply, stdEvenQuadraticForm_apply, Fin.sum_univ_succ]
  have h0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1))) = 0 := rfl
  have hlast : (⟨2 * (m + 1) - 1 - (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1))) =
      ⟨2 * m + 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [h0, hlast]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : (⟨j.succ.1, by omega⟩ : Fin (2 * (m + 1))) = ⟨j.1 + 1, by omega⟩ := rfl
  have hj2 : (⟨2 * (m + 1) - 1 - j.succ.1, by omega⟩ : Fin (2 * (m + 1))) =
      ⟨(2 * m - 1 - j.1) + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [hj1, hj2]

/-- The four-dimensional orthogonal group `O(4, K)` over an algebraically closed field `K` of
prime characteristic is not acceptable. -/
theorem not_isAcceptable_evenOrthogonal_two
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K 2)) := by
  let N : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if i = 2 ∧ j = 3 then -1
      else 0
  have hN0 : N ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [N] at h01
  have hN2 : N * N = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [N]
  have hQ4 : ∀ v : Fin 4 → K,
      stdEvenQuadraticForm K 2 v = v 0 * v 3 + v 1 * v 2 := by
    intro v
    rw [stdEvenQuadraticForm_apply, Fin.sum_univ_two]
    rfl
  refine not_isAcceptable_orthogonalGroup_of_sq_zero (stdEvenQuadraticForm K 2) N hN0 hN2 ?_ ?_
  · intro c v
    rw [hQ4, hQ4]
    have h0 : ((1 + c • N) *ᵥ v) 0 = v 0 + c * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, N]
    have h1 : ((1 + c • N) *ᵥ v) 1 = v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, N]
    have h2 : ((1 + c • N) *ᵥ v) 2 = v 2 - c * v 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, N, sub_eq_add_neg]
    have h3 : ((1 + c • N) *ᵥ v) 3 = v 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, N]
    rw [h0, h1, h2, h3]
    ring
  · intro c₁ c₂ hc₁ hc₂
    let t : K := c₂ / c₁
    have ht : t ≠ 0 := div_ne_zero hc₂ hc₁
    let d : Fin 4 → K := ![t, 1, 1, t⁻¹]
    let dInv : Fin 4 → K := ![t⁻¹, 1, 1, t]
    let Pmat : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal d
    let Pinv : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal dInv
    have hP_val_inv : Pmat * Pinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ d i * dInv i) = fun _ ↦ 1 := by
        funext i
        fin_cases i <;> simp [d, dInv, ht]
      rw [h1, Matrix.diagonal_one]
    have hP_inv_val : Pinv * Pmat = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ dInv i * d i) = fun _ ↦ 1 := by
        funext i
        fin_cases i <;> simp [d, dInv, ht]
      rw [h1, Matrix.diagonal_one]
    let P : GL (Fin 4) K :=
      { val := Pmat
        inv := Pinv
        val_inv := hP_val_inv
        inv_val := hP_inv_val }
    refine ⟨P, ?_, ?_⟩
    · intro v
      rw [hQ4, hQ4]
      have h0 : (Pmat *ᵥ v) 0 = t * v 0 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h1 : (Pmat *ᵥ v) 1 = v 1 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h2 : (Pmat *ᵥ v) 2 = v 2 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      have h3 : (Pmat *ᵥ v) 3 = t⁻¹ * v 3 := by simp [Pmat, d, Matrix.mulVec_diagonal]
      change (Pmat *ᵥ v) 0 * (Pmat *ᵥ v) 3 + (Pmat *ᵥ v) 1 * (Pmat *ᵥ v) 2 =
        v 0 * v 3 + v 1 * v 2
      rw [h0, h1, h2, h3]
      field_simp [ht]
    · change Pmat * (1 + c₁ • N) * Pinv = 1 + c₂ • N
      have hPNP : Pmat * N * Pinv = t • N := by
        ext i j
        simp only [Pmat, Pinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
          smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp [N, d, dInv]
      calc
        Pmat * (1 + c₁ • N) * Pinv = Pmat * Pinv + c₁ • (Pmat * N * Pinv) := by
          simp [mul_add, add_mul]
        _ = 1 + (c₁ * t) • N := by rw [hP_val_inv, hPNP, smul_smul]
        _ = 1 + c₂ • N := by
          congr 2
          simp only [t]
          exact mul_div_cancel₀ c₂ hc₁

/-- For every `m ≥ 2`, the even orthogonal group `O(2m, K)` over an algebraically closed field `K`
of prime characteristic is not acceptable. -/
theorem not_isAcceptable_evenOrthogonal
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K m)) := by
  refine Nat.le_induction ?_ ?_ m hm
  · exact not_isAcceptable_evenOrthogonal_two
  · intro k _ ih hsucc
    exact ih (isAcceptable_evenOrthogonal_of_succ k hsucc)

end EvenOrthogonal

section MatrixEquivalence

private noncomputable def orthogonalGroupEquivUnitaryGroup
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {N : ℕ}
    (Q : QuadraticForm K (Fin N → K)) (J : Matrix (Fin N) (Fin N) K)
    (hpolar : ∀ u v : Fin N → K, QuadraticMap.polar Q u v = dotProduct u (J *ᵥ v)) :
    TauCeti.QuadraticMap.orthogonalGroup Q ≃*
      BruhatTits.unitaryGroup (RingHom.id K) J := by
  have h2reg : IsSMulRegular K (2 : K) :=
    fun a b hab ↦ mul_left_cancel₀ h2 (by simpa [smul_eq_mul] using hab)
  have hmat_iff : ∀ M : Matrix (Fin N) (Fin N) K,
      (∀ u v : Fin N → K, dotProduct (M *ᵥ u) (J *ᵥ (M *ᵥ v)) = dotProduct u (J *ᵥ v)) ↔
        Mᵀ * J * M = J := by
    intro M
    have hdot : ∀ u v : Fin N → K,
        dotProduct (M *ᵥ u) (J *ᵥ (M *ᵥ v)) = dotProduct u ((Mᵀ * J * M) *ᵥ v) := by
      intro u v
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    constructor
    · intro h
      ext i j
      have hij := h (Pi.single i 1) (Pi.single j 1)
      rw [hdot] at hij
      simpa [Matrix.mulVec_single, dotProduct_single] using hij
    · intro h u v
      rw [hdot, h]
  have hmem_unitary : ∀ g : TauCeti.QuadraticMap.orthogonalGroup Q,
      QuadraticMap.orthogonalToGeneralLinear Q g ∈ BruhatTits.unitaryGroup (RingHom.id K) J := by
    intro g
    rw [BruhatTits.mem_unitaryGroup_iff]
    set M : Matrix (Fin N) (Fin N) K :=
      ((QuadraticMap.orthogonalToGeneralLinear Q g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
    have hmap : M.map (RingHom.id K) = M := by
      ext i j
      rfl
    rw [hmap]
    refine (hmat_iff M).mp fun u v ↦ ?_
    rw [orthogonalToGeneralLinear_mulVec Q g u, orthogonalToGeneralLinear_mulVec Q g v,
      ← hpolar, ← hpolar]
    exact TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup g.2 u v
  let toU :
      TauCeti.QuadraticMap.orthogonalGroup Q →* BruhatTits.unitaryGroup (RingHom.id K) J :=
    { toFun := fun g ↦ ⟨QuadraticMap.orthogonalToGeneralLinear Q g, hmem_unitary g⟩
      map_one' := by
        apply Subtype.ext
        exact map_one _
      map_mul' := fun g₁ g₂ ↦ by
        apply Subtype.ext
        exact map_mul _ g₁ g₂ }
  refine MulEquiv.ofBijective toU ⟨?_, ?_⟩
  · intro g₁ g₂ h
    exact QuadraticMap.orthogonalToGeneralLinear_injective Q (congrArg Subtype.val h)
  · intro ⟨g, hg⟩
    rw [BruhatTits.mem_unitaryGroup_iff] at hg
    set M : Matrix (Fin N) (Fin N) K := (g : Matrix (Fin N) (Fin N) K)
    have hmap : M.map (RingHom.id K) = M := by
      ext i j
      rfl
    rw [hmap] at hg
    have hgl_orth : glToLinearEquiv g ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
      rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff_polar h2reg]
      intro u v
      rw [glToLinearEquiv_apply, glToLinearEquiv_apply, hpolar, hpolar]
      exact (hmat_iff M).mpr hg u v
    refine ⟨⟨glToLinearEquiv g, hgl_orth⟩, ?_⟩
    apply Subtype.ext
    exact orthogonalToGeneralLinear_glToLinearEquiv Q g hgl_orth

private theorem polar_stdEvenQuadraticForm {K : Type u} [Field K] (m : ℕ)
    (u v : Fin (2 * m) → K) :
    QuadraticMap.polar (stdEvenQuadraticForm K m) u v =
      dotProduct u (evenOrthogonalMatrix K m *ᵥ v) := by
  classical
  change stdEvenQuadraticForm K m (u + v) - stdEvenQuadraticForm K m u -
      stdEvenQuadraticForm K m v = dotProduct u (evenOrthogonalMatrix K m *ᵥ v)
  rw [stdEvenQuadraticForm_apply, stdEvenQuadraticForm_apply, stdEvenQuadraticForm_apply]
  have hmul : ∀ i : Fin (2 * m), (evenOrthogonalMatrix K m *ᵥ v) i = v i.rev := by
    intro i
    simp only [evenOrthogonalMatrix_def, Matrix.mulVec, dotProduct, antiDiag_apply]
    rw [Finset.sum_eq_single i.rev]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i.rev) hmem
  have hrhs : dotProduct u (evenOrthogonalMatrix K m *ᵥ v) =
      ∑ i : Fin (2 * m), u i * v i.rev := by
    simp only [dotProduct, hmul]
  rw [hrhs]
  have hlhs :
      (∑ i : Fin m, (u + v) ⟨i.1, by omega⟩ * (u + v) ⟨2 * m - 1 - i.1, by omega⟩) -
        (∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨2 * m - 1 - i.1, by omega⟩) -
        (∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - 1 - i.1, by omega⟩) =
      (∑ i : Fin m, u ⟨i.1, by omega⟩ * v ⟨2 * m - 1 - i.1, by omega⟩) +
        (∑ i : Fin m, u ⟨2 * m - 1 - i.1, by omega⟩ * v ⟨i.1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  rw [hlhs]
  have hsplit : ∑ i : Fin (2 * m), u i * v i.rev =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.1 < m), u i * v i.rev) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬ i.1 < m), u i * v i.rev) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) ↦ i.1 < m) _).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_ ?_
    · intro i _
      simp [i.2]
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)
    · intro j hj
      exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      have hrev : (⟨i.1, by omega⟩ : Fin (2 * m)).rev = ⟨2 * m - 1 - i.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [hrev]
  · refine Finset.sum_bij (fun i _ ↦ (⟨2 * m - 1 - i.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      omega
    · intro i₁ _ i₂ _ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      apply Fin.ext
      omega
    · intro j hj
      have hge : m ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      refine ⟨⟨2 * m - 1 - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only
      omega
    · intro i _
      have hrev : (⟨2 * m - 1 - i.1, by omega⟩ : Fin (2 * m)).rev = ⟨i.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [hrev]

private theorem polar_stdOddQuadraticForm {K : Type u} [Field K] (m : ℕ) (α : K)
    (u v : Fin (2 * m + 1) → K) :
    QuadraticMap.polar (stdOddQuadraticForm K m α) u v =
      dotProduct u (oddOrthogonalMatrix K m (2 * α) *ᵥ v) := by
  classical
  change stdOddQuadraticForm K m α (u + v) - stdOddQuadraticForm K m α u -
      stdOddQuadraticForm K m α v = dotProduct u (oddOrthogonalMatrix K m (2 * α) *ᵥ v)
  rw [stdOddQuadraticForm_apply, stdOddQuadraticForm_apply, stdOddQuadraticForm_apply]
  have hmul : ∀ i : Fin (2 * m + 1),
      (oddOrthogonalMatrix K m (2 * α) *ᵥ v) i =
        if i.1 = m then (2 * α) * v i else v i.rev := by
    intro i
    simp only [Matrix.mulVec, dotProduct, oddOrthogonalMatrix_apply]
    by_cases hm : i.1 = m
    · simp only [hm, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [hm]
      · intro j _ hj
        have hjm : j.1 ≠ m := fun h ↦ hj (Fin.ext (h.trans hm.symm))
        have hrev : i.rev ≠ j := by
          intro h
          apply hj
          rw [← h]
          apply Fin.ext
          simp only [Fin.val_rev]
          omega
        simp [hjm, hrev]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · simp only [hm, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single i.rev]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro hmem
        exact absurd (Finset.mem_univ i.rev) hmem
  have hrhs : dotProduct u (oddOrthogonalMatrix K m (2 * α) *ᵥ v) =
      (∑ i ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)), u i * v i.rev) +
        (2 * α) * u ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
    have hsum := Finset.add_sum_erase Finset.univ
      (fun i : Fin (2 * m + 1) ↦ u i * (oddOrthogonalMatrix K m (2 * α) *ᵥ v) i)
      (Finset.mem_univ (⟨m, by omega⟩ : Fin (2 * m + 1)))
    rw [dotProduct, ← hsum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [hmul i]
      simp [hne]
    · rw [hmul ⟨m, by omega⟩]
      simp only [↓reduceIte]
      ring
  rw [hrhs]
  have hlhs :
      ((∑ i : Fin m, (u + v) ⟨i.1, by omega⟩ * (u + v) ⟨2 * m - i.1, by omega⟩) +
          α * (u + v) ⟨m, by omega⟩ * (u + v) ⟨m, by omega⟩) -
        ((∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨2 * m - i.1, by omega⟩) +
          α * u ⟨m, by omega⟩ * u ⟨m, by omega⟩) -
        ((∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) +
          α * v ⟨m, by omega⟩ * v ⟨m, by omega⟩) =
      ((∑ i : Fin m, u ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) +
        (∑ i : Fin m, u ⟨2 * m - i.1, by omega⟩ * v ⟨i.1, by omega⟩)) +
        (2 * α) * u ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
    have hsum :
        (∑ i : Fin m, (u + v) ⟨i.1, by omega⟩ * (u + v) ⟨2 * m - i.1, by omega⟩) -
          (∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨2 * m - i.1, by omega⟩) -
          (∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) =
        (∑ i : Fin m, u ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) +
          (∑ i : Fin m, u ⟨2 * m - i.1, by omega⟩ * v ⟨i.1, by omega⟩) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    have hmid :
        α * (u + v) ⟨m, by omega⟩ * (u + v) ⟨m, by omega⟩ -
          α * u ⟨m, by omega⟩ * u ⟨m, by omega⟩ -
          α * v ⟨m, by omega⟩ * v ⟨m, by omega⟩ =
        (2 * α) * u ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
      simp only [Pi.add_apply]
      ring
    linear_combination hsum + hmid
  rw [hlhs]
  congr 1
  have hsplit :
      ∑ i ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)), u i * v i.rev =
      (∑ i ∈ (Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1))).filter
          (fun i : Fin (2 * m + 1) ↦ i.1 < m), u i * v i.rev) +
        (∑ i ∈ (Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1))).filter
          (fun i : Fin (2 * m + 1) ↦ ¬ i.1 < m), u i * v i.rev) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (2 * m + 1) ↦ i.1 < m) _).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin (2 * m + 1))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, i.2⟩
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m + 1) → ℕ) h)
    · intro j hj
      exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      have hrev : (⟨i.1, by omega⟩ : Fin (2 * m + 1)).rev = ⟨2 * m - i.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [hrev]
  · refine Finset.sum_bij (fun i _ ↦ (⟨2 * m - i.1, by omega⟩ : Fin (2 * m + 1))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_lt]
      refine ⟨?_, by omega⟩
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro i₁ _ i₂ _ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      apply Fin.ext
      omega
    · intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      have hne : j.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hj_mem.1).1 (Fin.ext h)
      have hge : m ≤ j.1 := not_lt.mp hj_mem.2
      refine ⟨⟨2 * m - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only
      omega
    · intro i _
      have hrev : (⟨2 * m - i.1, by omega⟩ : Fin (2 * m + 1)).rev = ⟨i.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [hrev]

/-- When `(2 : K) ≠ 0`, the quadratic-form even orthogonal group `O(2m, K)` is isomorphic to the
bilinear-form matrix group `{A ∈ GL(2m, K) | Aᵀ J_e A = J_e}`. -/
noncomputable def evenOrthogonalGroupEquivMatrix
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K m) ≃*
      BruhatTits.unitaryGroup (RingHom.id K) (evenOrthogonalMatrix K m) :=
  orthogonalGroupEquivUnitaryGroup h2 (stdEvenQuadraticForm K m) (evenOrthogonalMatrix K m)
    (polar_stdEvenQuadraticForm m)

@[simp]
theorem coe_evenOrthogonalGroupEquivMatrix_apply
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (stdEvenQuadraticForm K m)) :
    (evenOrthogonalGroupEquivMatrix h2 m g : GL (Fin (2 * m)) K) =
      QuadraticMap.orthogonalToGeneralLinear (stdEvenQuadraticForm K m) g := by
  rfl

/-- When `(2 : K) ≠ 0`, the quadratic-form odd orthogonal group `O(2m + 1, K)` for `Q_o(·; α)` is
isomorphic to the bilinear-form matrix group `{A ∈ GL(2m + 1, K) | Aᵀ J_o(2α) A = J_o(2α)}`. -/
noncomputable def oddOrthogonalGroupEquivMatrix
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) (α : K) :
    TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K m α) ≃*
      BruhatTits.unitaryGroup (RingHom.id K) (oddOrthogonalMatrix K m (2 * α)) :=
  orthogonalGroupEquivUnitaryGroup h2 (stdOddQuadraticForm K m α)
    (oddOrthogonalMatrix K m (2 * α)) (polar_stdOddQuadraticForm m α)

@[simp]
theorem coe_oddOrthogonalGroupEquivMatrix_apply
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) (α : K)
    (g : TauCeti.QuadraticMap.orthogonalGroup (stdOddQuadraticForm K m α)) :
    (oddOrthogonalGroupEquivMatrix h2 m α g : GL (Fin (2 * m + 1)) K) =
      QuadraticMap.orthogonalToGeneralLinear (stdOddQuadraticForm K m α) g := by
  rfl

/-- For `p ≠ 2` and `m ≥ 2`, the bilinear-form matrix even orthogonal group
`{A ∈ GL(2m, K) | Aᵀ J_e A = J_e}` is not acceptable. -/
theorem not_isAcceptable_evenOrthogonalMatrix
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K) (evenOrthogonalMatrix K m)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP_ne_two hp2
  rw [← isAcceptable_iff_of_mulEquiv (evenOrthogonalGroupEquivMatrix h2 m)]
  exact not_isAcceptable_evenOrthogonal hm

/-- For `p ≠ 2`, `m ≥ 2`, and any `α : K`, the bilinear-form matrix odd orthogonal group
`{A ∈ GL(2m + 1, K) | Aᵀ J_o(α) A = J_o(α)}` is not acceptable. -/
theorem not_isAcceptable_oddOrthogonalMatrix
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (α : K) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K) (oddOrthogonalMatrix K m α)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP_ne_two hp2
  have h2α : 2 * (α / 2) = α := mul_div_cancel₀ α h2
  rw [← h2α, ← isAcceptable_iff_of_mulEquiv (oddOrthogonalGroupEquivMatrix h2 m (α / 2))]
  exact not_isAcceptable_oddOrthogonal (α / 2) hm

end MatrixEquivalence

end Papers.arxiv_2303_01133
