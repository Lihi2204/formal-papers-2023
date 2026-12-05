module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.HigherGauging

/-!
# Cochain Trivialization and Non-Anomaly Criterion for Higher Gauging

Formalization of the cochain extraction theorem for basis-independent higher-gauging data
(`HigherGauging.exists_cochains`, `HigherGauging.exists_ofCochains`) and the equivalence
between the 3-coboundary condition $F = d\tau$ and the order-spin criterion
$\theta_h^{O_h} = 1$ from Section 2.2.1 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 484–511) of
`arXiv:2311.13680v1`, proved from standard Lean axioms.

## Main declarations

- `HigherGauging.exists_cochains`: every `HigherGauging A` is realized by explicit
  cochains $(\tau, \sigma)$ in any `CyclicBasis A`.
- `HigherGauging.exists_ofCochains`: exact reconstruction `ofCochains B D.Q τ σ = D`.
- `exists_threeCoboundaryOn_iff_topSpin_pow_order`: $Q$ is non-anomalous iff
  $\theta_h^{\mathrm{addOrderOf}\;h} = 1$ for all $h \in Q$.
- `exists_threeCoboundaryOn_iff_order_nsmul_quadratic`: additive-quadratic form of non-anomaly.
-/

public section

open TauCeti

universe u

namespace Papers.arxiv_2311_13680

section

variable {A : FiniteQuadraticModule.{u}}

private theorem expCircle_injective : Function.Injective expCircle := fun x y h ↦ by
  have hm : expCircle x * expCircle (-y) = 1 := by
    rw [h, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, expCircle_eq_one_iff] at hm
  exact sub_eq_zero.mp hm

private theorem characterModule_add_apply {M : Type*} [AddCommGroup M]
    (c₁ c₂ : CharacterModule M) (x : M) : (c₁ + c₂) x = c₁ x + c₂ x := rfl

private noncomputable def expCircleUnit (x : AddCircle (1 : ℚ)) : ℂˣ :=
  ⟨expCircle x, expCircle (-x),
    by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

private theorem expCircleUnit_add (x y : AddCircle (1 : ℚ)) :
    expCircleUnit (x + y) = expCircleUnit x * expCircleUnit y :=
  Units.ext (AddChar.map_add_eq_mul expCircle x y)

private theorem expCircleUnit_sub (x y : AddCircle (1 : ℚ)) :
    expCircleUnit (x - y) = expCircleUnit x / expCircleUnit y := Units.ext <| by
  change expCircle (x - y) = expCircle x * expCircle (-y)
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]

private def coboundary2Add {G : Type*} [AddCommGroup G] (t : G → G → AddCircle (1 : ℚ))
    (x y z : G) : AddCircle (1 : ℚ) := t y z + t x (y + z) - (t (x + y) z + t x y)

private theorem coboundary2Add_add {G : Type*} [AddCommGroup G]
    (t₁ t₂ : G → G → AddCircle (1 : ℚ)) (x y z : G) :
    coboundary2Add (fun a b ↦ t₁ a b + t₂ a b) x y z =
      coboundary2Add t₁ x y z + coboundary2Add t₂ x y z := by dsimp only [coboundary2Add]; abel

private theorem add_self_of_two_nsmul {M : Type*} [AddCommGroup M] {a : M} (h : 2 • a = 0) :
    a + a = 0 := two_nsmul a ▸ h

private theorem neg_of_two_nsmul {M : Type*} [AddCommGroup M] {a : M} (h : 2 • a = 0) :
    -a = a := neg_eq_iff_add_eq_zero.mpr (add_self_of_two_nsmul h)

private structure IsGoodAddPair {G : Type*} [AddCommGroup G]
    (F : G → G → G → AddCircle (1 : ℚ)) (R : G → G → AddCircle (1 : ℚ)) : Prop where
  F_add : ∀ x₁ x₂ y z, F (x₁ + x₂) y z = F x₁ y z + F x₂ y z
  F_comm : ∀ x y z, F x y z = F x z y
  F_cocycle : ∀ x y₁ y₂ y₃, F x y₂ y₃ + F x y₁ (y₂ + y₃) = F x (y₁ + y₂) y₃ + F x y₁ y₂
  F_two : ∀ x y z, 2 • F x y z = 0
  F_zero_right : ∀ x y, F x y 0 = 0
  R_add_right : ∀ x y₁ y₂, R x (y₁ + y₂) = R x y₁ + R x y₂ + F x y₁ y₂
  R_add_left : ∀ x₁ x₂ y, R (x₁ + x₂) y = R x₁ y + R x₂ y + F y x₁ x₂
  R_self : ∀ x, R x x = 0
  R_swap : ∀ x y, R x y + R y x = 0

private theorem IsGoodAddPair.pullback {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {F : G → G → G → AddCircle (1 : ℚ)} {R : G → G → AddCircle (1 : ℚ)}
    (h : IsGoodAddPair F R) (f : G' →+ G) :
    IsGoodAddPair (fun x y z ↦ F (f x) (f y) (f z)) (fun x y ↦ R (f x) (f y)) :=
  { F_add := fun x₁ x₂ y z ↦ by rw [map_add, h.F_add], F_comm := fun _ _ _ ↦ h.F_comm _ _ _,
    F_cocycle := fun _ _ _ _ ↦ by rw [map_add, map_add, h.F_cocycle],
    F_two := fun _ _ _ ↦ h.F_two _ _ _,
    F_zero_right := fun _ _ ↦ by rw [map_zero, h.F_zero_right],
    R_add_right := fun _ _ _ ↦ by rw [map_add, h.R_add_right],
    R_add_left := fun _ _ _ ↦ by rw [map_add, h.R_add_left],
    R_self := fun _ ↦ h.R_self _, R_swap := fun _ _ ↦ h.R_swap _ _ }

private theorem IsGoodAddPair.F_zero_left {G : Type*} [AddCommGroup G]
    {F : G → G → G → AddCircle (1 : ℚ)} {R : G → G → AddCircle (1 : ℚ)}
    (h : IsGoodAddPair F R) (y z : G) : F 0 y z = 0 :=
  add_left_cancel (by rw [← h.F_add 0 0 y z, zero_add, add_zero])

private theorem IsGoodAddPair.R_zero_right {G : Type*} [AddCommGroup G]
    {F : G → G → G → AddCircle (1 : ℚ)} {R : G → G → AddCircle (1 : ℚ)}
    (h : IsGoodAddPair F R) (x : G) : R x 0 = 0 :=
  add_left_cancel (by
    rw [add_zero, ← add_zero (R x 0 + R x 0), ← h.F_zero_right x 0, ← h.R_add_right x 0 0,
      zero_add])

private theorem IsGoodAddPair.R_zero_left {G : Type*} [AddCommGroup G]
    {F : G → G → G → AddCircle (1 : ℚ)} {R : G → G → AddCircle (1 : ℚ)}
    (h : IsGoodAddPair F R) (y : G) : R 0 y = 0 :=
  add_left_cancel (by
    rw [add_zero, ← add_zero (R 0 y + R 0 y), ← h.F_zero_right y 0, ← h.R_add_left 0 0 y,
      zero_add])

private def prefixCocycle {r : ℕ} (c : ZMod r → ZMod r → AddCircle (1 : ℚ)) (k : ℕ) :
    AddCircle (1 : ℚ) := ∑ s ∈ Finset.range k, c (s : ZMod r) 1

private theorem prefixCocycle_step {r : ℕ} {c : ZMod r → ZMod r → AddCircle (1 : ℚ)}
    (hc : ∀ x y z, c y z + c x (y + z) = c (x + y) z + c x y) (hz : ∀ x, c x 0 = 0) (b k : ℕ) :
    prefixCocycle c (b + k) =
      prefixCocycle c b + prefixCocycle c k + c (b : ZMod r) (k : ZMod r) := by
  induction k with
  | zero => simp [prefixCocycle, hz]
  | succ k ih =>
    have h1 := hc (b : ZMod r) (k : ZMod r) 1; dsimp only [prefixCocycle] at ih ⊢
    rw [Nat.add_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_add,
      Nat.cast_succ]
    exact (by abel : _ = (∑ s ∈ Finset.range b, c ↑s 1) + (∑ s ∈ Finset.range k, c ↑s 1) +
      (c (↑b + ↑k) 1 + c ↑b ↑k)).trans (by rw [← h1]; abel)

private theorem IsGoodAddPair.trivialize_zmod {r : ℕ} [NeZero r]
    {F : ZMod r → ZMod r → ZMod r → AddCircle (1 : ℚ)}
    {R : ZMod r → ZMod r → AddCircle (1 : ℚ)} (h : IsGoodAddPair F R) :
    ∃ t : ZMod r → ZMod r → AddCircle (1 : ℚ),
      (∀ x y z, coboundary2Add t x y z = F x y z) ∧ (∀ x y, R x y + (t x y - t y x) = 0) := by
  let hat : ZMod r → ℕ → AddCircle (1 : ℚ) := fun x k ↦ prefixCocycle (F x) k
  have hhat_add : ∀ x₁ x₂ k, hat (x₁ + x₂) k = hat x₁ k + hat x₂ k := fun x₁ x₂ k ↦ by
    dsimp only [hat, prefixCocycle]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ h.F_add _ _ _ _
  have hhat_two : ∀ x k, 2 • hat x k = 0 := fun x k ↦ by
    dsimp only [hat, prefixCocycle]; rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun s _ ↦ h.F_two _ _ _
  have hR_right : ∀ x (k : ℕ), R x (k : ZMod r) = k • R x 1 + hat x k := fun x k ↦ by
    induction k with
    | zero => simp [hat, prefixCocycle, h.R_zero_right]
    | succ k ih =>
      rw [Nat.cast_succ, h.R_add_right, ih, succ_nsmul]; dsimp only [hat, prefixCocycle]
      rw [Finset.sum_range_succ]; abel
  have hR_left : ∀ (a : ℕ) y, R (a : ZMod r) y = a • R 1 y + hat y a := fun a y ↦ by
    induction a with
    | zero => simp [hat, prefixCocycle, h.R_zero_left]
    | succ a ih =>
      rw [Nat.cast_succ, h.R_add_left, ih, succ_nsmul]; dsimp only [hat, prefixCocycle]
      rw [Finset.sum_range_succ]; abel
  have hhat_step : ∀ x b c, hat x (b + c) = hat x b + hat x c + F x (b : ZMod r) (c : ZMod r) :=
    fun x ↦ prefixCocycle_step (h.F_cocycle x) (h.F_zero_right x)
  have hhat_cast : ∀ (a : ℕ) k, hat (a : ZMod r) k = a • hat 1 k := fun a k ↦ by
    induction a with
    | zero => simp [hat, prefixCocycle, h.F_zero_left]
    | succ a ih => rw [Nat.cast_succ, hhat_add, ih, succ_nsmul]
  have hhat_r : ∀ x, hat x r = 0 := fun x ↦ by
    have hr := hR_right 1 r
    rw [CharP.cast_eq_zero, h.R_zero_right, h.R_self 1, smul_zero, zero_add] at hr
    rw [← ZMod.natCast_zmod_val x, hhat_cast, ← hr, smul_zero]
  let t : ZMod r → ZMod r → AddCircle (1 : ℚ) := fun x y ↦ hat x y.val
  have ht_mod : ∀ x (y z : ZMod r), hat x (y.val + z.val) = t x (y + z) := fun x y z ↦ by
    have hy := ZMod.val_lt y; have hz := ZMod.val_lt z; dsimp only [t]; rw [ZMod.val_add]
    by_cases hlt : y.val + z.val < r
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : y.val + z.val = (y.val + z.val - r) + r := by omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]
      conv_lhs => rw [hsub, hhat_step, hhat_r, CharP.cast_eq_zero (ZMod r) r, h.F_zero_right,
        add_zero, add_zero]
  refine ⟨t, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · have hstep := hhat_step x y.val z.val
    rw [ht_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hstep
    dsimp only [coboundary2Add, t] at hstep ⊢; rw [hstep, hhat_add x y z.val]; abel
  · have hr := hR_right 1 y.val; rw [ZMod.natCast_zmod_val, h.R_self 1, smul_zero, zero_add] at hr
    have hl := hR_left x.val y
    rw [ZMod.natCast_zmod_val, hr, ← hhat_cast x.val y.val, ZMod.natCast_zmod_val] at hl
    rw [hl]
    exact (by abel : (t x y + t y x) + (t x y - t y x) = t x y + t x y).trans
      (add_self_of_two_nsmul (hhat_two x y.val))

private theorem IsGoodAddPair.trivialize_prod {G₁ : Type*} [AddCommGroup G₁] {r : ℕ} [NeZero r]
    {F : G₁ × ZMod r → G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ)}
    {R : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ)} (h : IsGoodAddPair F R)
    (ih : ∃ t₁ : G₁ → G₁ → AddCircle (1 : ℚ),
      (∀ x y z, coboundary2Add t₁ x y z = F (x, 0) (y, 0) (z, 0)) ∧
      (∀ x y, R (x, 0) (y, 0) + (t₁ x y - t₁ y x) = 0)) :
    ∃ t : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ),
      (∀ x y z, coboundary2Add t x y z = F x y z) ∧ (∀ x y, R x y + (t x y - t y x) = 0) := by
  obtain ⟨t₁, ht₁_cob, ht₁_alt⟩ := ih
  obtain ⟨t₂, ht₂_cob, ht₂_alt⟩ := (h.pullback (AddMonoidHom.inr G₁ (ZMod r))).trivialize_zmod
  have ht₂_cob' : ∀ a b c : ZMod r, coboundary2Add t₂ a b c = F (0, a) (0, b) (0, c) := ht₂_cob
  have ht₂_alt' : ∀ a b : ZMod r, R (0, a) (0, b) + (t₂ a b - t₂ b a) = 0 := ht₂_alt
  let φ : G₁ → ℕ → AddCircle (1 : ℚ) :=
    fun u k ↦ prefixCocycle (fun a b ↦ F (u, 0) (0, a) (0, b)) k
  have hφ_add : ∀ u v k, φ (u + v) k = φ u k + φ v k := fun u v k ↦ by
    dsimp only [φ, prefixCocycle]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show (u + v, (0 : ZMod r)) = (u, 0) + (v, 0) from Prod.ext rfl (add_zero 0).symm,
        h.F_add]
  have hφ_two : ∀ u k, 2 • φ u k = 0 := fun u k ↦ by
    dsimp only [φ, prefixCocycle]; rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun s _ ↦ h.F_two _ _ _
  have hφ_step : ∀ u b c,
      φ u (b + c) = φ u b + φ u c + F (u, 0) (0, (b : ZMod r)) (0, (c : ZMod r)) := fun u ↦
    prefixCocycle_step (fun a b c ↦ by
      simpa [Prod.mk_add_mk] using h.F_cocycle (u, 0) (0, a) (0, b) (0, c))
      (fun a ↦ h.F_zero_right (u, 0) (0, a))
  let χ : G₁ → AddCircle (1 : ℚ) := fun u ↦ φ u r
  let cBit : ZMod r → ZMod r → ℕ := fun a b ↦ if a.val + b.val < r then 0 else 1
  have hcBit_eq : ∀ a b : ZMod r, (a + b).val + r * cBit a b = a.val + b.val := fun a b ↦ by
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; dsimp only [cBit]; rw [ZMod.val_add]
    split_ifs with hlt
    · rw [Nat.mod_eq_of_lt hlt, mul_zero, add_zero]
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]; omega
  have hφ_mod : ∀ u (a b : ZMod r),
      φ u (a + b).val = φ u a.val + φ u b.val + F (u, 0) (0, a) (0, b) + cBit a b • χ u := by
    intro u a b
    have hst := hφ_step u a.val b.val; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hst
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; dsimp only [cBit, χ]; split_ifs with hlt
    · rw [show (a + b).val = a.val + b.val by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt], hst,
        zero_smul, add_zero]
    · have hm : a.val + b.val = (a + b).val + r := by
        rw [ZMod.val_add, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]
        omega
      have hzr : ((0 : G₁), (r : ZMod r)) = 0 := by ext <;> simp [CharP.cast_eq_zero]
      rw [hm, hφ_step, hzr, h.F_zero_right, add_zero] at hst
      rw [one_smul, ← hst, add_assoc, add_self_of_two_nsmul (hφ_two u r), add_zero]
  let μ : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ) := fun x y ↦ -R (0, x.2) (y.1, 0)
  let ν : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ) := fun x y ↦ F x (y.1, 0) (0, y.2)
  let σs : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ) := fun x y ↦
    φ x.1 y.2.val + φ y.1 x.2.val + cBit x.2 y.2 • χ (x.1 + y.1)
  let t : G₁ × ZMod r → G₁ × ZMod r → AddCircle (1 : ℚ) := fun x y ↦
    ((t₁ x.1 y.1 + t₂ x.2 y.2) + μ x y) + (ν x y + σs x y)
  refine ⟨t, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ↦ ?_, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_⟩
  · have hc_μ : coboundary2Add μ (x₁, x₂) (y₁, y₂) (z₁, z₂) =
        F (0, x₂) (y₁, 0) (z₁, 0) + F (z₁, 0) (0, x₂) (0, y₂) := by
      dsimp only [coboundary2Add, μ, Prod.fst_add, Prod.snd_add]
      rw [show ((y₁ + z₁ : G₁), (0 : ZMod r)) = (y₁, 0) + (z₁, 0) from
          Prod.ext rfl (add_zero 0).symm,
        show ((0 : G₁), x₂ + y₂) = (0, x₂) + (0, y₂) from Prod.ext (add_zero 0).symm rfl,
        h.R_add_right, h.R_add_left]
      exact (by abel : _ = -F (0, x₂) (y₁, 0) (z₁, 0) + F (z₁, 0) (0, x₂) (0, y₂)).trans
        (by rw [neg_of_two_nsmul (h.F_two _ _ _)])
    have hc_ν : coboundary2Add ν (x₁, x₂) (y₁, y₂) (z₁, z₂) =
        F (x₁, x₂) (y₁ + z₁, 0) (0, y₂ + z₂) - F (x₁, x₂) (z₁, 0) (0, z₂) -
          F (x₁, x₂) (y₁, 0) (0, y₂) := by
      dsimp only [coboundary2Add, ν, Prod.fst_add, Prod.snd_add]; rw [h.F_add (x₁, x₂)]; abel
    have hc_σs : coboundary2Add σs (x₁, x₂) (y₁, y₂) (z₁, z₂) =
        F (x₁, 0) (0, y₂) (0, z₂) + F (z₁, 0) (0, x₂) (0, y₂) := by
      have hc_p1 : coboundary2Add (fun a b : G₁ × ZMod r ↦ φ a.1 b.2.val)
          (x₁, x₂) (y₁, y₂) (z₁, z₂) = F (x₁, 0) (0, y₂) (0, z₂) + cBit y₂ z₂ • χ x₁ := by
        dsimp only [coboundary2Add, Prod.fst_add, Prod.snd_add]; rw [hφ_add x₁ y₁, hφ_mod]; abel
      have hc_p2 : coboundary2Add (fun a b : G₁ × ZMod r ↦ φ b.1 a.2.val)
          (x₁, x₂) (y₁, y₂) (z₁, z₂) = -(F (z₁, 0) (0, x₂) (0, y₂) + cBit x₂ y₂ • χ z₁) := by
        dsimp only [coboundary2Add, Prod.fst_add, Prod.snd_add]; rw [hφ_add y₁ z₁, hφ_mod]; abel
      have hc_p3 : coboundary2Add (fun a b : G₁ × ZMod r ↦ cBit a.2 b.2 • χ (a.1 + b.1))
          (x₁, x₂) (y₁, y₂) (z₁, z₂) = cBit y₂ z₂ • χ x₁ + cBit x₂ y₂ • χ z₁ := by
        have hχ_add : ∀ u v, χ (u + v) = χ u + χ v := fun u v ↦ hφ_add u v r
        have hχ_two : ∀ u, 2 • χ u = 0 := fun u ↦ hφ_two u r
        have hsmul_mod : ∀ (u : G₁) (a b : ℕ), a ≡ b [MOD 2] → a • χ u = b • χ u :=
          fun u a b hab ↦ by
            have hmod : ∀ n, n • χ u = (n % 2) • χ u := fun n ↦ by
              conv_lhs => rw [← Nat.div_add_mod n 2]
              rw [add_nsmul, mul_comm, mul_nsmul', hχ_two, smul_zero, zero_add]
            rw [hmod a, hmod b, hab]
        have hc_coc : cBit y₂ z₂ + cBit x₂ (y₂ + z₂) = cBit (x₂ + y₂) z₂ + cBit x₂ y₂ := by
          have e1 := hcBit_eq y₂ z₂; have e2 := hcBit_eq x₂ (y₂ + z₂)
          have e3 := hcBit_eq (x₂ + y₂) z₂; have e4 := hcBit_eq x₂ y₂
          have e5 : (x₂ + (y₂ + z₂)).val = (x₂ + y₂ + z₂).val := by rw [add_assoc]
          exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) (by linarith)
        have hneg_smul : ∀ (n : ℕ) (u : G₁), -(n • χ u) = n • χ u := fun n u ↦
          neg_of_two_nsmul (by rw [← mul_nsmul', mul_comm, mul_nsmul', hχ_two, smul_zero])
        dsimp only [coboundary2Add, Prod.fst_add, Prod.snd_add]; simp only [hχ_add, smul_add]
        calc _ = (cBit x₂ (y₂ + z₂) • χ x₁ - cBit (x₂ + y₂) z₂ • χ x₁ - cBit x₂ y₂ • χ x₁) +
                  (cBit y₂ z₂ • χ y₁ + cBit x₂ (y₂ + z₂) • χ y₁ -
                    (cBit (x₂ + y₂) z₂ • χ y₁ + cBit x₂ y₂ • χ y₁)) +
                  (cBit y₂ z₂ • χ z₁ + cBit x₂ (y₂ + z₂) • χ z₁ -
                    cBit (x₂ + y₂) z₂ • χ z₁) := by abel
          _ = (cBit x₂ (y₂ + z₂) + cBit (x₂ + y₂) z₂ + cBit x₂ y₂) • χ x₁ + 0 +
                (cBit y₂ z₂ + cBit x₂ (y₂ + z₂) + cBit (x₂ + y₂) z₂) • χ z₁ := by
            congr 2
            · simp only [sub_eq_add_neg, hneg_smul, add_nsmul]
            · rw [← add_nsmul, ← add_nsmul, hc_coc, sub_self]
            · simp only [sub_eq_add_neg, hneg_smul, add_nsmul]
          _ = _ := by rw [add_zero, hsmul_mod x₁ _ (cBit y₂ z₂) (by rw [Nat.ModEq]; omega),
              hsmul_mod z₁ _ (cBit x₂ y₂) (by rw [Nat.ModEq]; omega)]
      have hσ_def : σs = fun a b ↦
          (φ a.1 b.2.val + φ b.1 a.2.val) + cBit a.2 b.2 • χ (a.1 + b.1) := rfl
      rw [hσ_def, coboundary2Add_add, coboundary2Add_add, hc_p1, hc_p2, hc_p3]
      have h2 : cBit y₂ z₂ • χ x₁ + cBit y₂ z₂ • χ x₁ = 0 :=
        add_self_of_two_nsmul (by rw [← mul_nsmul', mul_comm, mul_nsmul', hφ_two x₁ r, smul_zero])
      exact (by abel : _ = F (x₁, 0) (0, y₂) (0, z₂) - F (z₁, 0) (0, x₂) (0, y₂) +
        (cBit y₂ z₂ • χ x₁ + cBit y₂ z₂ • χ x₁)).trans
        (by rw [h2, add_zero, sub_eq_add_neg, neg_of_two_nsmul (h.F_two _ _ _)])
    have hbi_coc : ∀ w : G₁ × ZMod r, F w (y₁, y₂) (z₁, z₂) =
        F w (y₁, 0) (z₁, 0) + F w (0, y₂) (0, z₂) + F w (y₁ + z₁, 0) (0, y₂ + z₂) -
          F w (y₁, 0) (0, y₂) - F w (z₁, 0) (0, z₂) := fun w ↦ by
      let u₁ : G₁ × ZMod r := (y₁, 0); let u₂ : G₁ × ZMod r := (0, y₂)
      let v₁ : G₁ × ZMod r := (z₁, 0); let v₂ : G₁ × ZMod r := (0, z₂)
      have c1 := h.F_cocycle w u₁ u₂ (v₁ + v₂); have c2 := h.F_cocycle w u₂ v₁ v₂
      have c3 := h.F_cocycle w u₁ v₁ (u₂ + v₂); have c4 := h.F_cocycle w v₁ u₂ v₂
      rw [show u₂ + (v₁ + v₂) = v₁ + (u₂ + v₂) by abel] at c1
      rw [add_comm u₂ v₁, h.F_comm w u₂ v₁] at c2
      have hdiff1 : F w u₂ (v₁ + v₂) - F w v₁ (u₂ + v₂) = F w u₂ v₂ - F w v₁ v₂ := by
        have hd := congrArg₂ (· - ·) c2 c4; rw [sub_self] at hd
        exact eq_of_sub_eq_zero ((by abel :
          (F w u₂ (v₁ + v₂) - F w v₁ (u₂ + v₂)) - (F w u₂ v₂ - F w v₁ v₂) =
            (F w v₁ v₂ + F w u₂ (v₁ + v₂)) - (F w u₂ v₂ + F w v₁ (u₂ + v₂))).trans hd)
      have hd2 := congrArg₂ (· - ·) c1 c3
      have hsum : F w (u₁ + u₂) (v₁ + v₂) =
          F w u₁ v₁ + F w u₂ v₂ + F w (u₁ + v₁) (u₂ + v₂) - F w u₁ u₂ - F w v₁ v₂ :=
        eq_of_sub_eq_zero <| by
          have hbridge :
              (F w (u₁ + u₂) (v₁ + v₂) -
                (F w u₁ v₁ + F w u₂ v₂ + F w (u₁ + v₁) (u₂ + v₂) - F w u₁ u₂ - F w v₁ v₂)) =
                ((F w (u₁ + u₂) (v₁ + v₂) + F w u₁ u₂) -
                  (F w (u₁ + v₁) (u₂ + v₂) + F w u₁ v₁)) -
                ((F w u₂ (v₁ + v₂) + F w u₁ (v₁ + (u₂ + v₂))) -
                  (F w v₁ (u₂ + v₂) + F w u₁ (v₁ + (u₂ + v₂)))) +
                ((F w u₂ (v₁ + v₂) - F w v₁ (u₂ + v₂)) - (F w u₂ v₂ - F w v₁ v₂)) := by abel
          rw [hbridge, ← hd2, hdiff1, sub_self, zero_add, sub_self]
      rw [show (y₁, y₂) = u₁ + u₂ from Prod.ext (add_zero y₁).symm (zero_add y₂).symm,
        show (z₁, z₂) = v₁ + v₂ from Prod.ext (add_zero z₁).symm (zero_add z₂).symm, hsum,
        show u₁ + v₁ = (y₁ + z₁, (0 : ZMod r)) from Prod.ext rfl (add_zero 0),
        show u₂ + v₂ = ((0 : G₁), y₂ + z₂) from Prod.ext (add_zero 0) rfl]
    have hx_split : (x₁, x₂) = (x₁, (0 : ZMod r)) + ((0 : G₁), x₂) :=
      Prod.ext (add_zero x₁).symm (zero_add x₂).symm
    dsimp only [t]
    rw [coboundary2Add_add, coboundary2Add_add, coboundary2Add_add, coboundary2Add_add]
    change coboundary2Add t₁ x₁ y₁ z₁ + coboundary2Add t₂ x₂ y₂ z₂ +
      coboundary2Add μ (x₁, x₂) (y₁, y₂) (z₁, z₂) +
      (coboundary2Add ν (x₁, x₂) (y₁, y₂) (z₁, z₂) +
        coboundary2Add σs (x₁, x₂) (y₁, y₂) (z₁, z₂)) = _
    rw [ht₁_cob, ht₂_cob', hc_μ, hc_ν, hc_σs]
    conv_rhs => rw [hx_split, h.F_add, hbi_coc (x₁, 0), hbi_coc (0, x₂)]
    rw [hx_split, h.F_add (x₁, 0) (0, x₂) (y₁ + z₁, 0), h.F_add (x₁, 0) (0, x₂) (z₁, 0),
      h.F_add (x₁, 0) (0, x₂) (y₁, 0)]
    have h2 : F (z₁, 0) (0, x₂) (0, y₂) + F (z₁, 0) (0, x₂) (0, y₂) = 0 :=
      add_self_of_two_nsmul (h.F_two _ _ _)
    have hcancel :
        F (x₁, 0) (y₁, 0) (z₁, 0) + F (0, x₂) (0, y₂) (0, z₂) +
            (F (0, x₂) (y₁, 0) (z₁, 0) + F (z₁, 0) (0, x₂) (0, y₂)) +
            (F (x₁, 0) (y₁ + z₁, 0) (0, y₂ + z₂) + F (0, x₂) (y₁ + z₁, 0) (0, y₂ + z₂) -
                (F (x₁, 0) (z₁, 0) (0, z₂) + F (0, x₂) (z₁, 0) (0, z₂)) -
                (F (x₁, 0) (y₁, 0) (0, y₂) + F (0, x₂) (y₁, 0) (0, y₂)) +
              (F (x₁, 0) (0, y₂) (0, z₂) + F (z₁, 0) (0, x₂) (0, y₂))) =
          (F (x₁, 0) (y₁, 0) (z₁, 0) + F (x₁, 0) (0, y₂) (0, z₂) +
                F (x₁, 0) (y₁ + z₁, 0) (0, y₂ + z₂) - F (x₁, 0) (y₁, 0) (0, y₂) -
              F (x₁, 0) (z₁, 0) (0, z₂) +
            (F (0, x₂) (y₁, 0) (z₁, 0) + F (0, x₂) (0, y₂) (0, z₂) +
                F (0, x₂) (y₁ + z₁, 0) (0, y₂ + z₂) - F (0, x₂) (y₁, 0) (0, y₂) -
              F (0, x₂) (z₁, 0) (0, z₂))) +
            (F (z₁, 0) (0, x₂) (0, y₂) + F (z₁, 0) (0, x₂) (0, y₂)) := by abel
    rw [hcancel, h2, add_zero]
  · have hσs_sym : σs (x₁, x₂) (y₁, y₂) = σs (y₁, y₂) (x₁, x₂) := by
      dsimp only [σs, cBit]; rw [add_comm x₁ y₁, add_comm x₂.val y₂.val]; abel
    have hx_split : (x₁, x₂) = (x₁, (0 : ZMod r)) + ((0 : G₁), x₂) :=
      Prod.ext (add_zero x₁).symm (zero_add x₂).symm
    have hy_split : (y₁, y₂) = (y₁, (0 : ZMod r)) + ((0 : G₁), y₂) :=
      Prod.ext (add_zero y₁).symm (zero_add y₂).symm
    have hR_exp : R (x₁, x₂) (y₁, y₂) = R (x₁, 0) (y₁, 0) + R (0, x₂) (0, y₂) +
        R (x₁, 0) (0, y₂) + R (0, x₂) (y₁, 0) + ν (x₁, x₂) (y₁, y₂) + ν (y₁, y₂) (x₁, x₂) := by
      dsimp only [ν]
      conv_lhs => rw [hx_split, h.R_add_left, hy_split, h.R_add_right (x₁, 0),
        h.R_add_right (0, x₂), ← hy_split]
      conv_rhs => rw [hx_split, h.F_add (x₁, 0) (0, x₂) (y₁, 0) (0, y₂)]
      abel
    dsimp only [t, μ]; rw [hσs_sym, hR_exp]
    have h2 : ν (x₁, x₂) (y₁, y₂) + ν (x₁, x₂) (y₁, y₂) = 0 :=
      add_self_of_two_nsmul (h.F_two _ _ _)
    calc _ = (R (x₁, 0) (y₁, 0) + (t₁ x₁ y₁ - t₁ y₁ x₁)) +
          (R (0, x₂) (0, y₂) + (t₂ x₂ y₂ - t₂ y₂ x₂)) + (R (x₁, 0) (0, y₂) + R (0, y₂) (x₁, 0)) +
          (ν (x₁, x₂) (y₁, y₂) + ν (x₁, x₂) (y₁, y₂)) := by abel
      _ = 0 := by rw [ht₁_alt, ht₂_alt', h.R_swap (x₁, 0) (0, y₂), h2]; simp

private theorem IsGoodAddPair.trivialize_pi_fin :
    ∀ (m : ℕ) (n : Fin m → ℕ) [∀ i, NeZero (n i)]
      {F : (∀ i, ZMod (n i)) → (∀ i, ZMod (n i)) → (∀ i, ZMod (n i)) → AddCircle (1 : ℚ)}
      {R : (∀ i, ZMod (n i)) → (∀ i, ZMod (n i)) → AddCircle (1 : ℚ)}, IsGoodAddPair F R →
      ∃ t : (∀ i, ZMod (n i)) → (∀ i, ZMod (n i)) → AddCircle (1 : ℚ),
        (∀ x y z, coboundary2Add t x y z = F x y z) ∧ (∀ x y, R x y + (t x y - t y x) = 0)
  | 0, _, _, _, _, h => ⟨fun _ _ ↦ 0,
      fun x _ _ ↦ by rw [Subsingleton.elim x 0, h.F_zero_left]; simp [coboundary2Add],
      fun x y ↦ by rw [Subsingleton.elim x 0, Subsingleton.elim y 0, h.R_self]; simp⟩
  | m + 1, n, _, _, _, h => by
    let eSplit : ((∀ i : Fin m, ZMod (n i.castSucc)) × ZMod (n (Fin.last m))) ≃+
        (∀ i : Fin (m + 1), ZMod (n i)) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last m))
        left_inv := fun p ↦ by ext i <;> simp
        right_inv := fun f ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_add' := fun p q ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    have hp := h.pullback eSplit.toAddMonoidHom
    obtain ⟨tP, htP_cob, htP_alt⟩ := hp.trivialize_prod
      (IsGoodAddPair.trivialize_pi_fin m (fun i ↦ n i.castSucc)
        (hp.pullback (AddMonoidHom.inl _ _)))
    refine ⟨fun x y ↦ tP (eSplit.symm x) (eSplit.symm y), fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [coboundary2Add]; rw [map_add, map_add]
      simpa [coboundary2Add, eSplit.apply_symm_apply] using
        htP_cob (eSplit.symm x) (eSplit.symm y) (eSplit.symm z)
    · simpa [eSplit.apply_symm_apply] using htP_alt (eSplit.symm x) (eSplit.symm y)

theorem HigherGauging.exists_cochains (B : CyclicBasis A) (D : HigherGauging A) :
    ∃ (τ σ : D.Q → D.Q → ℂˣ), IsThreeCoboundaryOn B D.Q τ ∧ IsTwoCocycleOn D.Q σ ∧
      ∀ g h : D.Q, xiFromCochains B τ σ g h = D.xiComplex g h := by
  let F : D.Q → D.Q → D.Q → AddCircle (1 : ℚ) := fun x y z ↦ fPhase B x.1 y.1 z.1
  let R : D.Q → D.Q → AddCircle (1 : ℚ) := fun h g ↦ rPhase B h.1 g.1 - D.ξ g h
  have hgood : IsGoodAddPair F R :=
    { F_add := fun x₁ x₂ y z ↦ fPhase_add_left B x₁.1 x₂.1 y.1 z.1
      F_comm := fun x y z ↦ fPhase_comm B x.1 y.1 z.1
      F_cocycle := fun x y₁ y₂ y₃ ↦ fPhase_cocycle_right B x.1 y₁.1 y₂.1 y₃.1
      F_two := fun x y z ↦ two_nsmul_fPhase B x.1 y.1 z.1
      F_zero_right := fun x y ↦ fPhase_zero_right B x.1 y.1
      R_add_right := fun x y₁ y₂ ↦ by
        dsimp only [R, F]; rw [AddSubgroup.coe_add, rPhase_add_right, map_add,
          characterModule_add_apply]; abel
      R_add_left := fun x₁ x₂ y ↦ by
        dsimp only [R, F]; rw [AddSubgroup.coe_add, rPhase_add_left, map_add]; abel
      R_self := fun x ↦ by dsimp only [R]; rw [rPhase_self, D.diag_eq, sub_self]
      R_swap := fun x y ↦ by
        dsimp only [R]
        exact (by abel : rPhase B x.1 y.1 - D.ξ y x + (rPhase B y.1 x.1 - D.ξ x y) =
          (rPhase B x.1 y.1 + rPhase B y.1 x.1) - (D.ξ y x + D.ξ x y)).trans
          (by rw [rPhase_mul_swap, D.xi_add_swap, A.pairing_comm, sub_self]) }
  obtain ⟨m, n, _, ⟨e⟩⟩ := nonempty_cyclicBasis_of_finite D.Q
  obtain ⟨tP, htP_cob, htP_alt⟩ := (hgood.pullback e.toAddMonoidHom).trivialize_pi_fin m n
  let t : D.Q → D.Q → AddCircle (1 : ℚ) := fun x y ↦ tP (e.symm x) (e.symm y)
  let τ : D.Q → D.Q → ℂˣ := fun x y ↦ expCircleUnit (t x y)
  refine ⟨τ, fun _ _ ↦ 1, (isThreeCoboundaryOn_iff B D.Q τ).mpr fun h₁ h₂ h₃ ↦ ?_,
    (isTwoCocycleOn_iff D.Q fun _ _ ↦ 1).mpr fun _ _ _ ↦ by simp, fun g h ↦ ?_⟩
  · have hc := htP_cob (e.symm h₁) (e.symm h₂) (e.symm h₃); dsimp only [coboundary2Add, F] at hc
    change t h₂ h₃ + tP (e.symm h₁) (e.symm h₂ + e.symm h₃) -
      (tP (e.symm h₁ + e.symm h₂) (e.symm h₃) + t h₁ h₂) =
      fPhase B (e (e.symm h₁)).1 (e (e.symm h₂)).1 (e (e.symm h₃)).1 at hc
    rw [← map_add, ← map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hc
    change t h₂ h₃ + t h₁ (h₂ + h₃) - (t (h₁ + h₂) h₃ + t h₁ h₂) = fPhase B h₁.1 h₂.1 h₃.1 at hc
    have hu : expCircleUnit (t h₂ h₃ + t h₁ (h₂ + h₃) - (t (h₁ + h₂) h₃ + t h₁ h₂)) =
        (τ h₂ h₃ * τ h₁ (h₂ + h₃)) / (τ (h₁ + h₂) h₃ * τ h₁ h₂) := by
      dsimp only [τ]; rw [expCircleUnit_sub, expCircleUnit_add, expCircleUnit_add]
    rw [← expCircle_fPhase, ← hc]; exact congrArg Units.val hu
  · have ha := htP_alt (e.symm h) (e.symm g); dsimp only [R] at ha
    change rPhase B (e (e.symm h)).1 (e (e.symm g)).1 - D.ξ (e (e.symm g)) (e (e.symm h)) +
      (t h g - t g h) = 0 at ha
    rw [e.apply_symm_apply, e.apply_symm_apply] at ha
    have heq : rPhase B h.1 g.1 + (t h g - t g h) = D.ξ g h :=
      eq_of_sub_eq_zero (by rw [← ha]; abel)
    have hu : ((τ h g * 1) / (τ g h * 1) : ℂˣ) = expCircleUnit (t h g - t g h) := by
      dsimp only [τ]; rw [mul_one, mul_one, expCircleUnit_sub]
    rw [xiFromCochains_apply, hu, ← expCircle_rPhase]
    change expCircle (rPhase B h.1 g.1) * expCircle (t h g - t g h) = _
    rw [← AddChar.map_add_eq_mul, heq, HigherGauging.xiComplex_apply]

theorem HigherGauging.exists_ofCochains (B : CyclicBasis A) (D : HigherGauging A) :
    ∃ (τ σ : D.Q → D.Q → ℂˣ) (hτ : IsThreeCoboundaryOn B D.Q τ) (hσ : IsTwoCocycleOn D.Q σ),
      HigherGauging.ofCochains B D.Q τ σ hτ hσ = D := by
  obtain ⟨τ, σ, hτ, hσ, hxi⟩ := D.exists_cochains B
  refine ⟨τ, σ, hτ, hσ,
    HigherGauging.ext (HigherGauging.ofCochains_Q B D.Q τ σ hτ hσ) fun g h hg hh ↦
      expCircle_injective ?_⟩
  rw [← HigherGauging.xiComplex_apply, ← HigherGauging.xiComplex_apply,
    HigherGauging.ofCochains_xiComplex, hxi]

theorem exists_threeCoboundaryOn_iff_topSpin_pow_order (B : CyclicBasis A) (Q : AddSubgroup A) :
    (∃ τ : Q → Q → ℂˣ, IsThreeCoboundaryOn B Q τ) ↔
      ∀ h ∈ Q, topSpin A h ^ addOrderOf h = 1 := by
  refine ⟨fun ⟨τ, hτ⟩ h hh ↦ topSpin_pow_addOrderOf_eq_one_of_isThreeCoboundaryOn hτ hh,
    fun hspin ↦ ?_⟩
  obtain ⟨D, rfl⟩ := exists_higherGauging_of_order_nsmul_quadratic Q
    fun h hh ↦ (topSpin_pow_addOrderOf_eq_one_iff h).mp (hspin h hh)
  obtain ⟨τ, _, hτ, _, _⟩ := D.exists_cochains B; exact ⟨τ, hτ⟩

theorem exists_threeCoboundaryOn_iff_order_nsmul_quadratic (B : CyclicBasis A)
    (Q : AddSubgroup A) : (∃ τ : Q → Q → ℂˣ, IsThreeCoboundaryOn B Q τ) ↔
      ∀ h ∈ Q, addOrderOf h • A.quadratic h = 0 := by
  rw [exists_threeCoboundaryOn_iff_topSpin_pow_order]
  exact forall₂_congr fun h _ ↦ topSpin_pow_addOrderOf_eq_one_iff h

end

end Papers.arxiv_2311_13680
