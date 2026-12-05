module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On a polynomial
   bound for the orbital diameter of primitive affine groups", arXiv:2305.03460 (v1),
   https://arxiv.org/abs/2305.03460v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03460.OrbitalDigraph

/-!
# Full General Linear Group Primitive Affine Witnesses

This module constructs under standard Lean axioms the full general linear group family
$G = \top \le \mathrm{GL}_d(\mathbb{F}_p)$ ($2 \le d$) of finite primitive affine permutation
groups $V G = V \rtimes G$ over prime fields $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ satisfying
the standing hypotheses of Saveliy V. Skresanov, *On a polynomial bound for the orbital diameter
of primitive affine groups* (`arXiv:2305.03460v1`, `main.tex`,
Section 1 lines 63–80). All public declarations live in `namespace Papers.arxiv_2305_03460`:

- Explicit elementary transvection `Papers.arxiv_2305_03460.transvectionZeroOne` of order $p$,
  witnessing $p \mid |\mathrm{GL}_d(\mathbb{F}_p)|$ via Lagrange's theorem
  (`Papers.arxiv_2305_03460.prime_dvd_card_top_fin`).
- Irreducibility of $\top \le \mathrm{GL}_d(F)$ over any field $F$ for $1 \le d$
  (`Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_top_fin`), affine primitivity of
  $\mathrm{AGL}_d(\mathbb{F}_p)$
  (`Papers.arxiv_2305_03460.isPreprimitive_semidirectSubgroup_top_fin`), and exact directed
  orbital diameter
  $\overrightarrow{\mathrm{diam}}(\mathbb{F}_p^d, \mathrm{GL}_d(\mathbb{F}_p)) = 1$
  (`Papers.arxiv_2305_03460.affineOrbitalDiam_top_fin_eq_one`).
- Joint-hypothesis non-vacuity benchmarks in both the small-characteristic regime ($p = 2$,
  $d = 2$, $p < 9 d^2$) and the large-characteristic Karatsuba regime ($p = 83$, $d = 3$,
  $9 d^2 \le p$).

## Main declarations

- `Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_top_fin`,
  `Papers.arxiv_2305_03460.isPreprimitive_semidirectSubgroup_top_fin`,
  `Papers.arxiv_2305_03460.affineOrbitalDiam_top_fin_eq_one`
- `Papers.arxiv_2305_03460.transvectionZeroOne`,
  `Papers.arxiv_2305_03460.transvectionZeroOne_def`,
  `Papers.arxiv_2305_03460.transvectionZeroOne_smul`,
  `Papers.arxiv_2305_03460.transvectionZeroOne_coe_apply`,
  `Papers.arxiv_2305_03460.transvectionZeroOne_inv_smul`,
  `Papers.arxiv_2305_03460.transvectionZeroOne_pow_smul`,
  `Papers.arxiv_2305_03460.orderOf_transvectionZeroOne`,
  `Papers.arxiv_2305_03460.prime_dvd_card_top_fin`
- `Papers.arxiv_2305_03460.witness_top_fin_two_zmod_two`,
  `Papers.arxiv_2305_03460.witness_top_fin_three_zmod_83`

## Source correspondence

- `main.tex` (`arXiv:2305.03460v1`):
  - Section 1 (`lines 63–70` and `line 80`): intended-domain inhabitation of Theorem 1 for full
    general linear groups $\mathrm{GL}_d(\mathbb{F}_p)$ in both small and large characteristic —
    `Papers.arxiv_2305_03460.prime_dvd_card_top_fin`,
    `Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_top_fin`,
    `Papers.arxiv_2305_03460.isPreprimitive_semidirectSubgroup_top_fin`,
    `Papers.arxiv_2305_03460.affineOrbitalDiam_top_fin_eq_one`,
    `Papers.arxiv_2305_03460.witness_top_fin_two_zmod_two`,
    `Papers.arxiv_2305_03460.witness_top_fin_three_zmod_83`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03460

open AffineGeneralLinearGroup
open scoped BigOperators Pointwise

/-! ### 1. Full general linear group $\top \le \mathrm{GL}_d(F)$ and transvection witnesses -/

section FullGeneralLinearGroup

/-- Linear equivalence on `Fin d → F` sending the standard basis vector `Pi.single i₀ 1` to any
vector `v` with `v i₀ ≠ 0`. -/
private def sendSingleLinearEquiv {F : Type*} [Field F] {d : ℕ} (i₀ : Fin d) (v : Fin d → F)
    (hv : v i₀ ≠ 0) : (Fin d → F) ≃ₗ[F] (Fin d → F) where
  toFun x i := if i = i₀ then v i₀ * x i₀ else x i + v i * x i₀
  invFun y i := if i = i₀ then (v i₀)⁻¹ * y i₀ else y i - v i * ((v i₀)⁻¹ * y i₀)
  left_inv x := funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [inv_mul_cancel_left₀ hv]
    · simp [hi, inv_mul_cancel_left₀ hv]
  right_inv y := funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [mul_inv_cancel_left₀ hv]
    · simp [hi]
  map_add' x y := funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [mul_add]
    · simp only [Pi.add_apply, hi, ↓reduceIte]; ring
  map_smul' c x := funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hi, ↓reduceIte]; ring

private lemma sendSingleLinearEquiv_single {F : Type*} [Field F] {d : ℕ} (i₀ : Fin d)
    (v : Fin d → F) (hv : v i₀ ≠ 0) :
    sendSingleLinearEquiv i₀ v hv (Pi.single i₀ 1 : Fin d → F) = v := funext fun i ↦ by
  by_cases hi : i = i₀
  · subst hi; simp [sendSingleLinearEquiv]
  · simp [sendSingleLinearEquiv, hi]

/-- Transitivity of `LinearMap.GeneralLinearGroup F (Fin d → F)` on nonzero vectors over a field
`F`. -/
private lemma exists_generalLinearGroup_fin_smul_eq {F : Type*} [Field F] {d : ℕ}
    {u w : Fin d → F} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ g : LinearMap.GeneralLinearGroup F (Fin d → F), g • u = w := by
  obtain ⟨i₀, hui₀⟩ := Function.ne_iff.mp hu
  obtain ⟨j₀, hwj₀⟩ := Function.ne_iff.mp hw
  let eSwap : (Fin d → F) ≃ₗ[F] (Fin d → F) := LinearEquiv.funCongrLeft F F (Equiv.swap i₀ j₀)
  have heSwap : eSwap (Pi.single i₀ 1 : Fin d → F) = (Pi.single j₀ 1 : Fin d → F) :=
    funext fun k ↦ by
      change (Pi.single i₀ 1 : Fin d → F) (Equiv.swap i₀ j₀ k) = (Pi.single j₀ 1 : Fin d → F) k
      by_cases hk : k = j₀
      · subst hk; simp
      · have hne : Equiv.swap i₀ j₀ k ≠ i₀ := fun hEq ↦
          hk (by simpa using congrArg (Equiv.swap i₀ j₀) hEq)
        simp [hk, hne]
  let e :=
    (sendSingleLinearEquiv i₀ u hui₀).symm.trans (eSwap.trans (sendSingleLinearEquiv j₀ w hwj₀))
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, ?_⟩
  change sendSingleLinearEquiv j₀ w hwj₀ (eSwap ((sendSingleLinearEquiv i₀ u hui₀).symm u)) = w
  have hu_symm : (sendSingleLinearEquiv i₀ u hui₀).symm u = (Pi.single i₀ 1 : Fin d → F) :=
    (LinearEquiv.symm_apply_eq _).mpr (sendSingleLinearEquiv_single i₀ u hui₀).symm
  rw [hu_symm, heSwap, sendSingleLinearEquiv_single]

/-- Over any field $F$ and positive dimension $1 \le d$, the full general linear group
$\top \le \mathrm{GL}_d(F)$ acts irreducibly on $\mathrm{Fin}\, d \to F$. -/
theorem isIrreducibleLinearSubgroup_top_fin {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    IsIrreducibleLinearSubgroup
      (⊤ : Subgroup (LinearMap.GeneralLinearGroup F (Fin d → F))) := by
  rw [isIrreducibleLinearSubgroup_iff]
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun h ⟨0, by omega⟩)⟩, fun W hInv ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    obtain ⟨u, huW, hu0⟩ : ∃ u ∈ W, u ≠ 0 := by
      by_contra! hall
      exact hW (eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot F).mpr (hall y hy))
    by_cases hw0 : w = 0
    · exact hw0 ▸ W.zero_mem
    · obtain ⟨g, hgu⟩ := exists_generalLinearGroup_fin_smul_eq hu0 hw0
      exact hgu ▸ hInv g (Subgroup.mem_top g) u huW

/-- Over a prime field $\mathbb{Z}/p\mathbb{Z}$ and positive dimension $1 \le d$, the full affine
general linear group `semidirectSubgroup ⊤` acts preprimitively on `Fin d → ZMod p`. -/
theorem isPreprimitive_semidirectSubgroup_top_fin {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    MulAction.IsPreprimitive
      (semidirectSubgroup
        (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))))
      (Fin d → ZMod p) :=
  isPreprimitive_semidirectSubgroup (isIrreducibleLinearSubgroup_top_fin hd)

/-- For every prime $p$ and dimension $1 \le d$, the full general linear group
$\top \le \mathrm{GL}_d(\mathbb{F}_p)$ has directed affine orbital diameter $1$ (corresponding to
$2$-transitivity of $\mathrm{AGL}_d(\mathbb{F}_p)$ on $\mathbb{F}_p^d$). -/
theorem affineOrbitalDiam_top_fin_eq_one {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    affineOrbitalDiam
      (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))) = 1 := by
  have hG : IsIrreducibleLinearSubgroup
      (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))) :=
    isIrreducibleLinearSubgroup_top_fin hd
  refine le_antisymm ?_ (Nat.succ_le_of_lt (affineOrbitalDiam_pos hG))
  rw [affineOrbitalDiam_le_iff_forall_orbit_sumset hG 1]
  intro v hv
  rw [one_nsmul]
  refine Set.eq_univ_of_forall fun w ↦ ?_
  by_cases hw0 : w = 0
  · exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr hw0)
  · obtain ⟨g, hgv⟩ := exists_generalLinearGroup_fin_smul_eq hv hw0
    exact Set.mem_union_left _ ⟨⟨g, Subgroup.mem_top g⟩, hgv⟩

/-- Elementary transvection in $\mathrm{GL}_d(\mathbb{F}_p)$ (`2 ≤ d`) acting by
$v \mapsto \mathrm{update}\, v\, 0\, (v_0 + v_1)$, with inverse subtracting $v_1$ from coordinate
$0$. -/
def transvectionZeroOne (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v ↦ Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ + v ⟨1, by omega⟩)
      invFun := fun v ↦ Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ - v ⟨1, by omega⟩)
      left_inv := fun v ↦ funext fun i ↦ by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp
        · simp [hi]
      right_inv := fun v ↦ funext fun i ↦ by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp
        · simp [hi]
      map_add' := fun x y ↦ funext fun i ↦ by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp only [Pi.add_apply, Function.update_self]; ring
        · simp [hi]
      map_smul' := fun c x ↦ funext fun i ↦ by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.update_self]; ring
        · simp [hi] }

/-- Pointwise scalar-action definition of `transvectionZeroOne p d hd`. -/
lemma transvectionZeroOne_def (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (v : Fin d → ZMod p) :
    transvectionZeroOne p d hd • v =
      Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
  rfl

/-- Scalar-action evaluation of `transvectionZeroOne p d hd`. -/
@[simp, grind =] theorem transvectionZeroOne_smul (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d)
    (v : Fin d → ZMod p) :
    transvectionZeroOne p d hd • v =
      Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
  rfl

/-- Linear-map evaluation of `transvectionZeroOne p d hd`. -/
@[simp, grind =] theorem transvectionZeroOne_coe_apply (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d)
    (v : Fin d → ZMod p) :
    (transvectionZeroOne p d hd : (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p)) v =
      Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
  rfl

/-- Scalar-action evaluation of `(transvectionZeroOne p d hd)⁻¹`. -/
@[simp, grind =] theorem transvectionZeroOne_inv_smul (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d)
    (v : Fin d → ZMod p) :
    (transvectionZeroOne p d hd)⁻¹ • v =
      Function.update v ⟨0, by omega⟩ (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) := by
  rfl

/-- Iterated powers `(transvectionZeroOne p d hd) ^ n` add `(n : ZMod p) * v ⟨1, _⟩` to coordinate
`0` while fixing all other coordinates. -/
theorem transvectionZeroOne_pow_smul (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (n : ℕ)
    (v : Fin d → ZMod p) :
    (transvectionZeroOne p d hd ^ n) • v =
      Function.update v ⟨0, by omega⟩
        (v ⟨0, by omega⟩ + (n : ZMod p) * v ⟨1, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, transvectionZeroOne_smul]
    have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rw [Function.update_idem, Function.update_self, Function.update_of_ne h10]
    congr 1; push_cast; ring

/-- The elementary transvection `transvectionZeroOne p d hd` has multiplicative order $p$ in
$\mathrm{GL}_d(\mathbb{F}_p)$. -/
theorem orderOf_transvectionZeroOne (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    orderOf (transvectionZeroOne p d hd) = p := by
  refine orderOf_eq_prime ?_ ?_
  · refine Units.ext (LinearMap.ext fun v ↦ ?_)
    change (transvectionZeroOne p d hd ^ p) • v = v
    rw [transvectionZeroOne_pow_smul, CharP.cast_eq_zero, zero_mul, add_zero,
      Function.update_eq_self]
  · intro h1
    let e₁ : Fin d → ZMod p := Pi.single ⟨1, by omega⟩ 1
    have hEq : (transvectionZeroOne p d hd • e₁) ⟨0, by omega⟩ =
        ((1 : LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p)) • e₁) ⟨0, by omega⟩ := by
      rw [h1]
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [transvectionZeroOne_smul, Function.update_self, one_smul, e₁,
      Pi.single_eq_same, Pi.single_eq_of_ne h01, zero_add] at hEq
    exact one_ne_zero hEq

/-- For every prime $p$ and dimension $2 \le d$, $p$ divides the order of the full general linear
group $\top \le \mathrm{GL}_d(\mathbb{F}_p)$. -/
theorem prime_dvd_card_top_fin {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    p ∣ Nat.card
      (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))) := by
  have hdvd :
      orderOf (transvectionZeroOne p d hd) ∣
        Nat.card (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))) :=
    (⊤ : Subgroup _).orderOf_dvd_natCard (Subgroup.mem_top _)
  rwa [orderOf_transvectionZeroOne p d hd] at hdvd

/-- Concrete joint-hypothesis non-vacuity witness in the small-characteristic regime ($p = 2$,
$d = 2$, $p < 9 d^2$): $\top \le \mathrm{GL}_2(\mathbb{F}_2)$ acts irreducibly, its affine
semidirect group acts preprimitively, $2 \mid |\top|$, $2 < 9 \cdot 2^2$, and its directed orbital
diameter equals $1$. -/
theorem witness_top_fin_two_zmod_two :
    let G : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2)) := ⊤
    IsIrreducibleLinearSubgroup G ∧
      MulAction.IsPreprimitive (semidirectSubgroup G) (Fin 2 → ZMod 2) ∧
      2 ∣ Nat.card G ∧ 2 < 9 * 2 ^ 2 ∧ affineOrbitalDiam G = 1 :=
  ⟨isIrreducibleLinearSubgroup_top_fin (by omega),
    isPreprimitive_semidirectSubgroup_top_fin (by omega),
    prime_dvd_card_top_fin (by omega), by omega, affineOrbitalDiam_top_fin_eq_one (by omega)⟩

/-- Concrete joint-hypothesis non-vacuity witness in the large-characteristic Karatsuba regime
($p = 83$, $d = 3$, $9 d^2 = 81 \le 83$): $\top \le \mathrm{GL}_3(\mathbb{F}_{83})$ acts
irreducibly, its affine semidirect group acts preprimitively, $83 \mid |\top|$,
$9 \cdot 3^2 \le 83$, and its directed orbital diameter equals $1$. -/
theorem witness_top_fin_three_zmod_83 :
    let G : Subgroup (LinearMap.GeneralLinearGroup (ZMod 83) (Fin 3 → ZMod 83)) := ⊤
    IsIrreducibleLinearSubgroup G ∧
      MulAction.IsPreprimitive (semidirectSubgroup G) (Fin 3 → ZMod 83) ∧
      83 ∣ Nat.card G ∧ 9 * 3 ^ 2 ≤ 83 ∧ affineOrbitalDiam G = 1 := by
  have : Fact (Nat.Prime 83) := ⟨by decide⟩
  exact ⟨isIrreducibleLinearSubgroup_top_fin (by omega),
    isPreprimitive_semidirectSubgroup_top_fin (by omega),
    prime_dvd_card_top_fin (by omega), by omega, affineOrbitalDiam_top_fin_eq_one (by omega)⟩

end FullGeneralLinearGroup

end Papers.arxiv_2305_03460

end
