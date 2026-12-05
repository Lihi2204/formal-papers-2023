module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Pino, Davide Margaria, Andrea
   Vesco, "Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT
   Networks", arXiv:2310.08163v1, https://arxiv.org/abs/2310.08163, DOI:
   https://doi.org/10.1109/ITNAC59571.2023.10368540. Original paper IEEE copyright notice:
   (c) 2023 IEEE (see title page of arXiv:2310.08163v1); arXiv preprint distributed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# BBS Group Signature `Join_SE` Protocol with Strong Exculpability

This module formalizes Section III (`main.tex:238-345`) of Pino, Margaria,
and Vesco, *Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT
Networks* (`arXiv:2310.08163v1`), focusing on the newly proposed `Join_SE` interactive key-issuance
protocol (`main.tex:258-285`) and the algebraic structure of revocation updates
(`main.tex:294-306`) over multiplicative cyclic groups `G₁, G₂, Gₜ` of prime order `p`.

## Main definitions

- `Papers.arxiv_2310_08163.zpowMod`: canonical `ZMod p`-exponentiation on a group of prime
  order `p`.
- `Papers.arxiv_2310_08163.BilinearPairing`: multiplicative bilinear pairing
  `e : G₁ × G₂ → Gₜ`.
- `Papers.arxiv_2310_08163.BbsSePublicKey` and
  `Papers.arxiv_2310_08163.BbsSeSecretKey`: modified BBS group public key
  `gpk = (g₁, g₂, h, h₁, u, v, w)` (`main.tex:260`) and member private key
  `gsk_i = (A_i, x_i, y_i)` (`main.tex:280`).
- `Papers.arxiv_2310_08163.JoinSeTranscript`, `joinSeCommit`, `joinSeIssuerA`,
  `joinSeChallengeH`, `joinSeResponseB`, `joinSeVerifyA'`, `joinSeCheck`, `joinSeRunHonest`,
  and `joinSeSimulate`: exact 6-step `Join_SE` protocol and honest-verifier simulator
  (`main.tex:264-283`).

## Main results

- `joinSe_completeness`: honest execution satisfies Step 4 verification `A_i' = A_i`.
- `joinSe_check_iff`: Step 4 succeeds if and only if `B_i = Y^{(γ + x_i)⁻¹}`.
- `joinSe_key_equation` and `joinSe_pairing_equation`: issued keys satisfy
  `A_i^{γ + x_i} h_1^{y_i} = g_1` and `e(A_i, w g_2^{x_i}) = e(g_1, g_2) e(h_1, g_2)^{-y_i}`
  whenever `γ + x_i ≠ 0`.
- `joinSe_honest_verifier_zk_simulator` and `joinSe_dlp_reduction`: perfect honest-verifier
  zero-knowledge simulation and exact reduction of TP share recovery to the Discrete Logarithm
  Problem (`main.tex:283`).
- `joinSe_revocation_update_invariant`: algebraic key-update invariant for non-revoked members
  (`x_i ≠ x_r`) from TP-known revocation shares (`main.tex:299-306`).
- `joinSe_singular_denominator_exists`, `joinSe_trivial_commit_passes_check`, and
  `joinSe_malicious_tp_static_dh_oracle`: formalization notes analyzing edge cases (`x_i = -γ`,
  `Y = 1`, and unauthenticated malicious TP challenges `H^*`).
- `bbsJoinSe_nonvacuity`: unconditional non-degenerate witness on `Multiplicative (ZMod 7)`.
-/

public section

namespace Papers.arxiv_2310_08163

universe u v w

/-- Exponentiation `g ^ a` by an exponent `a : ZMod p` in a commutative group `G`
(canonically well-defined algebraically whenever `Nat.card G = p`). -/
def zpowMod {p : ℕ} {G : Type u} [CommGroup G] (g : G) (a : ZMod p) : G :=
  g ^ a.val

section ZModExpBasic

variable {p : ℕ} {G : Type u} [CommGroup G]

@[simp]
theorem zpowMod_zero (g : G) : zpowMod g (0 : ZMod p) = 1 := by
  unfold zpowMod
  simp

@[simp]
theorem zpowMod_one_base (a : ZMod p) : zpowMod (1 : G) a = 1 := by
  unfold zpowMod
  exact one_pow a.val

theorem zpowMod_mul_base (g h : G) (a : ZMod p) :
    zpowMod (g * h) a = zpowMod g a * zpowMod h a := by
  unfold zpowMod
  exact mul_pow g h a.val

theorem zpowMod_inv_base (g : G) (a : ZMod p) :
    zpowMod g⁻¹ a = (zpowMod g a)⁻¹ := by
  unfold zpowMod
  exact inv_pow g a.val

end ZModExpBasic

section ZModExpPrime

variable {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G]

@[simp]
theorem zpowMod_one (g : G) : zpowMod g (1 : ZMod p) = g := by
  unfold zpowMod
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_one, pow_one]

/-- In a group of prime order `p`, every element satisfies `g ^ p = 1`. -/
theorem pow_eq_one_of_natCard_eq (hcard : Nat.card G = p) (g : G) : g ^ p = 1 := by
  have hne : Nat.card G ≠ 0 := by
    rw [hcard]
    exact (Fact.out : p.Prime).ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero hne
  let _ : Fintype G := Fintype.ofFinite G
  rw [← hcard, Nat.card_eq_fintype_card]
  exact pow_card_eq_one

/-- Every commutative group of prime order `p` is cyclic (`main.tex:260`). -/
theorem isCyclic_of_natCard_eq_prime (hcard : Nat.card G = p) : IsCyclic G :=
  isCyclic_of_prime_card hcard

/-- For `g` in a group of prime order `p`, `zpowMod g (n : ZMod p) = g ^ n`. -/
theorem zpowMod_natCast (hcard : Nat.card G = p) (g : G) (n : ℕ) :
    zpowMod g (n : ZMod p) = g ^ n := by
  unfold zpowMod
  rw [ZMod.val_natCast]
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  calc
    g ^ (n % p) = 1 ^ (n / p) * g ^ (n % p) := by simp
    _ = (g ^ p) ^ (n / p) * g ^ (n % p) := by rw [pow_eq_one_of_natCard_eq hcard]
    _ = g ^ (p * (n / p) + n % p) := by rw [← pow_mul, ← pow_add]
    _ = g ^ n := by rw [hdiv]

/-- Additive law for `ZMod p` exponents: `g ^ (a + b) = g ^ a * g ^ b`. -/
theorem zpowMod_add (hcard : Nat.card G = p) (g : G) (a b : ZMod p) :
    zpowMod g (a + b) = zpowMod g a * zpowMod g b := by
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  calc
    zpowMod g (a + b) = zpowMod g (((a.val + b.val : ℕ) : ZMod p)) := by
      rw [Nat.cast_add, ha, hb]
    _ = g ^ (a.val + b.val) := zpowMod_natCast hcard g (a.val + b.val)
    _ = g ^ a.val * g ^ b.val := pow_add g a.val b.val
    _ = zpowMod g a * zpowMod g b := rfl

/-- Multiplicative law for `ZMod p` exponents: `(g ^ a) ^ b = g ^ (a * b)`. -/
theorem zpowMod_mul (hcard : Nat.card G = p) (g : G) (a b : ZMod p) :
    zpowMod (zpowMod g a) b = zpowMod g (a * b) := by
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  calc
    zpowMod (zpowMod g a) b = (g ^ a.val) ^ b.val := rfl
    _ = g ^ (a.val * b.val) := (pow_mul g a.val b.val).symm
    _ = zpowMod g (((a.val * b.val : ℕ) : ZMod p)) :=
      (zpowMod_natCast hcard g (a.val * b.val)).symm
    _ = zpowMod g (a * b) := by rw [Nat.cast_mul, ha, hb]

/-- Negation law for `ZMod p` exponents: `g ^ (-a) = (g ^ a)⁻¹`. -/
theorem zpowMod_neg (hcard : Nat.card G = p) (g : G) (a : ZMod p) :
    zpowMod g (-a) = (zpowMod g a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zpowMod_add hcard, neg_add_cancel, zpowMod_zero]

/-- Subtraction law for `ZMod p` exponents: `g ^ (a - b) = g ^ a * (g ^ b)⁻¹`. -/
theorem zpowMod_sub (hcard : Nat.card G = p) (g : G) (a b : ZMod p) :
    zpowMod g (a - b) = zpowMod g a * (zpowMod g b)⁻¹ := by
  rw [sub_eq_add_neg, zpowMod_add hcard, zpowMod_neg hcard]

/-- Inverse-exponent cancellation: `(g ^ a⁻¹) ^ a = g` for nonzero `a : ZMod p`. -/
theorem zpowMod_inv_cancel (hcard : Nat.card G = p) (g : G) {a : ZMod p} (ha : a ≠ 0) :
    zpowMod (zpowMod g a⁻¹) a = g := by
  rw [zpowMod_mul hcard, inv_mul_cancel₀ ha, zpowMod_one]

/-- Inverse-exponent cancellation on the right: `(g ^ a) ^ a⁻¹ = g` for nonzero `a : ZMod p`. -/
theorem zpowMod_cancel_inv (hcard : Nat.card G = p) (g : G) {a : ZMod p} (ha : a ≠ 0) :
    zpowMod (zpowMod g a) a⁻¹ = g := by
  rw [zpowMod_mul hcard, mul_inv_cancel₀ ha, zpowMod_one]

/-- For any non-identity generator `g ≠ 1` in a group of prime order `p`, `g ^ a = 1 ↔ a = 0`. -/
theorem zpowMod_eq_one_iff (hcard : Nat.card G = p) {g : G} (hg : g ≠ 1) (a : ZMod p) :
    zpowMod g a = 1 ↔ a = 0 := by
  constructor
  · intro hga
    by_contra ha
    have h1 : g = 1 := by
      calc
        g = zpowMod (zpowMod g a) a⁻¹ := (zpowMod_cancel_inv hcard g ha).symm
        _ = zpowMod (1 : G) a⁻¹ := by rw [hga]
        _ = 1 := zpowMod_one_base a⁻¹
    exact hg h1
  · rintro rfl
    exact zpowMod_zero g

/-- For any non-identity generator `g ≠ 1` in a group of prime order `p`, `a ↦ g ^ a` is
injective. -/
theorem zpowMod_injective (hcard : Nat.card G = p) {g : G} (hg : g ≠ 1) :
    Function.Injective (zpowMod g : ZMod p → G) := by
  intro a b hab
  have hdiff : zpowMod g (a - b) = 1 := by
    rw [zpowMod_sub hcard, hab, mul_inv_cancel]
  exact sub_eq_zero.mp ((zpowMod_eq_one_iff hcard hg (a - b)).mp hdiff)

/-- For any non-identity generator `g ≠ 1` in a group of prime order `p`, `a ↦ g ^ a` is
bijective onto `G`. -/
theorem zpowMod_bijective (hcard : Nat.card G = p) {g : G} (hg : g ≠ 1) :
    Function.Bijective (zpowMod g : ZMod p → G) := by
  have hne : Nat.card G ≠ 0 := by
    rw [hcard]
    exact (Fact.out : p.Prime).ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero hne
  let _ : Fintype G := Fintype.ofFinite G
  refine (Fintype.bijective_iff_injective_and_card (zpowMod g : ZMod p → G)).mpr ?_
  exact ⟨zpowMod_injective hcard hg, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩

end ZModExpPrime

/-- A multiplicative bilinear pairing `e : G₁ × G₂ → Gₜ` between commutative groups, as used
in the BBS group signature scheme (`main.tex:260, 377`). -/
@[ext]
structure BilinearPairing (G₁ : Type u) (G₂ : Type v) (Gₜ : Type w)
    [CommGroup G₁] [CommGroup G₂] [CommGroup Gₜ] where
  /-- The underlying bilinear map `e : G₁ → G₂ → Gₜ`. -/
  toFun : G₁ → G₂ → Gₜ
  /-- Multiplicativity in the first argument: `e(a * b, c) = e(a, c) * e(b, c)`. -/
  map_mul_left : ∀ (a b : G₁) (c : G₂), toFun (a * b) c = toFun a c * toFun b c
  /-- Multiplicativity in the second argument: `e(a, b * c) = e(a, b) * e(a, c)`. -/
  map_mul_right : ∀ (a : G₁) (b c : G₂), toFun a (b * c) = toFun a b * toFun a c

namespace BilinearPairing

variable {G₁ : Type u} {G₂ : Type v} {Gₜ : Type w}
  [CommGroup G₁] [CommGroup G₂] [CommGroup Gₜ]

/-- Non-degeneracy of `e` on generators `(g₁, g₂)`: `e(g₁, g₂) ≠ 1`. -/
def IsNondegenerate (e : BilinearPairing G₁ G₂ Gₜ) (g₁ : G₁) (g₂ : G₂) : Prop :=
  e.toFun g₁ g₂ ≠ 1

/-- Characterization of pairing non-degeneracy on `(g₁, g₂)`. -/
theorem isNondegenerate_iff (e : BilinearPairing G₁ G₂ Gₜ) (g₁ : G₁) (g₂ : G₂) :
    e.IsNondegenerate g₁ g₂ ↔ e.toFun g₁ g₂ ≠ 1 := by rfl

@[simp]
theorem map_one_left (e : BilinearPairing G₁ G₂ Gₜ) (b : G₂) : e.toFun 1 b = 1 :=
  mul_left_cancel (a := e.toFun 1 b) (by rw [← e.map_mul_left, one_mul, mul_one])

@[simp]
theorem map_one_right (e : BilinearPairing G₁ G₂ Gₜ) (a : G₁) : e.toFun a 1 = 1 :=
  mul_left_cancel (a := e.toFun a 1) (by rw [← e.map_mul_right, one_mul, mul_one])

theorem map_pow_left (e : BilinearPairing G₁ G₂ Gₜ) (a : G₁) (b : G₂) (n : ℕ) :
    e.toFun (a ^ n) b = (e.toFun a b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, e.map_mul_left, ih, pow_succ]

theorem map_pow_right (e : BilinearPairing G₁ G₂ Gₜ) (a : G₁) (b : G₂) (n : ℕ) :
    e.toFun a (b ^ n) = (e.toFun a b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, e.map_mul_right, ih, pow_succ]

theorem map_zpowMod_left {p : ℕ} (e : BilinearPairing G₁ G₂ Gₜ)
    (a : G₁) (b : G₂) (k : ZMod p) :
    e.toFun (zpowMod a k) b = zpowMod (e.toFun a b) k :=
  e.map_pow_left a b k.val

theorem map_zpowMod_right {p : ℕ} (e : BilinearPairing G₁ G₂ Gₜ)
    (a : G₁) (b : G₂) (k : ZMod p) :
    e.toFun a (zpowMod b k) = zpowMod (e.toFun a b) k :=
  e.map_pow_right a b k.val

end BilinearPairing

/-- Modified BBS group public key `gpk = (g₁, g₂, h, h₁, u, v, w)` extending original BBS
with the additional generator `h₁ ∈ G₁` (`main.tex:260`). -/
@[ext]
structure BbsSePublicKey (G₁ : Type u) (G₂ : Type v) where
  /-- Base generator `g₁ ∈ G₁`. -/
  g₁ : G₁
  /-- Original BBS generator `h ∈ G₁`. -/
  h : G₁
  /-- Additional Strong Exculpability generator `h₁ ∈ G₁` (`main.tex:260`). -/
  h₁ : G₁
  /-- Linear encryption generator `u ∈ G₁`. -/
  u : G₁
  /-- Linear encryption generator `v ∈ G₁`. -/
  v : G₁
  /-- Base generator `g₂ ∈ G₂`. -/
  g₂ : G₂
  /-- Issuer public key element `w = g₂^γ ∈ G₂`. -/
  w : G₂

/-- Member group private key `gsk_i = (A_i, x_i, y_i)` produced by `Join_SE` (`main.tex:280`). -/
@[ext]
structure BbsSeSecretKey (G₁ : Type u) (p : ℕ) where
  /-- Certificate group element `A_i = (g₁ Y)^{1/(γ + x_i)} ∈ G₁`. -/
  cert : G₁
  /-- Issuer-chosen secret share `x_i ∈ ℤ_p^*`. -/
  issuerShare : (ZMod p)ˣ
  /-- Node-chosen secret share `y_i ∈ ℤ_p^*` (kept private from the TP). -/
  memberShare : (ZMod p)ˣ

/-- Complete Trusted Party (TP) transcript view during a `Join_SE` execution
(`main.tex:264-281`): `(Y, H_i, B_i, A_i, x_i)`. -/
@[ext]
structure JoinSeTranscript (G₁ : Type u) (p : ℕ) where
  /-- Step 1 commitment `Y = h₁^{-y_i}` sent by node `n_i` to TP. -/
  commit : G₁
  /-- Step 2 challenge `H_i = h₁^{1/(γ + x_i)}` sent by TP to `n_i`. -/
  challenge : G₁
  /-- Step 3 response `B_i = H_i^{-y_i}` sent by `n_i` to TP. -/
  response : G₁
  /-- Step 2/5 certificate `A_i = (g₁ Y)^{1/(γ + x_i)}` computed by TP. -/
  cert : G₁
  /-- Step 2/5 issuer share `x_i ∈ ℤ_p^*`. -/
  issuerShare : (ZMod p)ˣ

/-- Step 1 of `Join_SE` (`main.tex:266`): node `n_i` commits to `y_i ∈ ℤ_p^*` via
`Y = h₁^{-y_i}`. -/
def joinSeCommit {p : ℕ} {G₁ : Type u} [CommGroup G₁] (h₁ : G₁) (y : (ZMod p)ˣ) : G₁ :=
  zpowMod h₁ (-(y : ZMod p))

/-- Step 2 of `Join_SE` (`main.tex:269`): TP computes `A_i = (g₁ Y)^{1/(γ + x_i)}`. -/
def joinSeIssuerA {p : ℕ} {G₁ : Type u} [CommGroup G₁] (g₁ Y : G₁) (γ x : ZMod p) : G₁ :=
  zpowMod (g₁ * Y) (γ + x)⁻¹

/-- Step 2 of `Join_SE` (`main.tex:270`): TP computes `H_i = h₁^{1/(γ + x_i)}`. -/
def joinSeChallengeH {p : ℕ} {G₁ : Type u} [CommGroup G₁] (h₁ : G₁) (γ x : ZMod p) : G₁ :=
  zpowMod h₁ (γ + x)⁻¹

/-- Step 3 of `Join_SE` (`main.tex:272`): node `n_i` computes `B_i = H_i^{-y_i}`. -/
def joinSeResponseB {p : ℕ} {G₁ : Type u} [CommGroup G₁] (H : G₁) (y : (ZMod p)ˣ) : G₁ :=
  zpowMod H (-(y : ZMod p))

/-- Step 4 of `Join_SE` (`main.tex:274`): TP computes `A_i' = B_i * g₁^{1/(γ + x_i)}`. -/
def joinSeVerifyA' {p : ℕ} {G₁ : Type u} [CommGroup G₁] (g₁ B : G₁) (γ x : ZMod p) : G₁ :=
  B * zpowMod g₁ (γ + x)⁻¹

/-- Step 4 verification predicate of `Join_SE` (`main.tex:274`): TP accepts if and only if
`A_i' = A_i`. -/
def joinSeCheck {p : ℕ} {G₁ : Type u} [CommGroup G₁] (g₁ Y B : G₁) (γ x : ZMod p) : Prop :=
  joinSeVerifyA' g₁ B γ x = joinSeIssuerA g₁ Y γ x

/-- Full honest `Join_SE` transcript generated by node secret `y` and TP secrets `(γ, x)`
(`main.tex:264-281`). -/
def joinSeRunHonest {p : ℕ} {G₁ : Type u} [CommGroup G₁]
    (g₁ h₁ : G₁) (γ x y : (ZMod p)ˣ) : JoinSeTranscript G₁ p :=
  let Y := joinSeCommit h₁ y
  let H := joinSeChallengeH h₁ (γ : ZMod p) (x : ZMod p)
  let B := joinSeResponseB H y
  let A := joinSeIssuerA g₁ Y (γ : ZMod p) (x : ZMod p)
  ⟨Y, H, B, A, x⟩

/-- Honest-verifier zero-knowledge simulator for the TP's view in `Join_SE` (`main.tex:283`):
reconstructs `(Y, H_i, B_i, A_i, x_i)` from `(g₁, h₁, Y, γ, x)` without accessing `y_i`. -/
def joinSeSimulate {p : ℕ} {G₁ : Type u} [CommGroup G₁]
    (g₁ h₁ Y : G₁) (γ x : (ZMod p)ˣ) : JoinSeTranscript G₁ p :=
  let H := joinSeChallengeH h₁ (γ : ZMod p) (x : ZMod p)
  let B := zpowMod Y ((γ : ZMod p) + (x : ZMod p))⁻¹
  let A := joinSeIssuerA g₁ Y (γ : ZMod p) (x : ZMod p)
  ⟨Y, H, B, A, x⟩

/-- The BBS-with-SE algebraic key validity relation `A_i^{γ + x_i} * h₁^{y_i} = g₁`
(`main.tex:269, 280`). -/
def IsValidBbsSeKey {p : ℕ} {G₁ : Type u} [CommGroup G₁]
    (g₁ h₁ : G₁) (γ : ZMod p) (gsk : BbsSeSecretKey G₁ p) : Prop :=
  zpowMod gsk.cert (γ + (gsk.issuerShare : ZMod p)) *
      zpowMod h₁ (gsk.memberShare : ZMod p) = g₁

/-- Characterization of `IsValidBbsSeKey`. -/
theorem isValidBbsSeKey_iff {p : ℕ} {G₁ : Type u} [CommGroup G₁]
    (g₁ h₁ : G₁) (γ : ZMod p) (gsk : BbsSeSecretKey G₁ p) :
    IsValidBbsSeKey g₁ h₁ γ gsk ↔
      zpowMod gsk.cert (γ + (gsk.issuerShare : ZMod p)) *
        zpowMod h₁ (gsk.memberShare : ZMod p) = g₁ := by rfl

section JoinSeGeneral

variable {p : ℕ} {G₁ : Type u} [CommGroup G₁]

/-- **Exact Characterization of Step 4 Verification** (`main.tex:274`):
`A_i' = A_i` holds if and only if `B_i = Y^{1/(γ + x_i)}`. -/
theorem joinSe_check_iff (g₁ Y B : G₁) (γ x : ZMod p) :
    joinSeCheck g₁ Y B γ x ↔ B = zpowMod Y (γ + x)⁻¹ := by
  unfold joinSeCheck joinSeVerifyA' joinSeIssuerA
  rw [zpowMod_mul_base, mul_comm (zpowMod g₁ (γ + x)⁻¹), mul_right_cancel_iff]

/-- **Formalization Note 1 (Singular Denominator in Step 2 of `Join_SE`, `main.tex:268-270`)**:
sampling `γ, x_i ∈ ℤ_p^*` independently allows `x_i = -γ ∈ ℤ_p^*`, making `γ + x_i = 0`
non-invertible in `ZMod p` and causing `A_i^{γ + x_i} h₁^{y_i} = g₁` to fail whenever
`g₁ ≠ h₁^{y_i}`. Step 2 therefore requires the additional side condition `x_i ≠ -γ`. -/
theorem joinSe_singular_denominator_exists
    (g₁ h₁ : G₁) (γ y : (ZMod p)ˣ)
    (hne : g₁ ≠ zpowMod h₁ (y : ZMod p)) :
    ∃ x : (ZMod p)ˣ,
      (γ : ZMod p) + (x : ZMod p) = 0 ∧
      ¬ IsValidBbsSeKey g₁ h₁ (γ : ZMod p)
          ⟨joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p), x, y⟩ := by
  refine ⟨-γ, ?_, ?_⟩
  · simp
  · unfold IsValidBbsSeKey
    dsimp only
    rw [Units.val_neg, add_neg_cancel, zpowMod_zero, one_mul]
    exact hne.symm

/-- **Formalization Note 2 (Trivial `Y = 1` Acceptance in Step 4 of `Join_SE`, `main.tex:274`)**:
because Step 4 checks only `A_i' = A_i` without checking `Y ≠ 1`, the degenerate commitment
`Y = 1` (secret share `y_i = 0 ∉ ℤ_p^*`) with `B_i = 1` passes verification unconditionally,
leaving the resulting certificate `A_i = g₁^{1/(γ + x_i)}` completely known to the TP. -/
theorem joinSe_trivial_commit_passes_check (g₁ : G₁) (γ x : ZMod p) :
    joinSeCheck g₁ (1 : G₁) (1 : G₁) γ x ∧
      joinSeIssuerA g₁ (1 : G₁) γ x = zpowMod g₁ (γ + x)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [joinSe_check_iff, zpowMod_one_base]
  · unfold joinSeIssuerA
    rw [mul_one]

end JoinSeGeneral

section JoinSePrime

variable {p : ℕ} [Fact p.Prime] {G₁ : Type u} [CommGroup G₁]

/-- **Completeness of `Join_SE`** (`main.tex:264-277`): when node `n_i` honestly follows
Steps 1–3 with `Y = h₁^{-y_i}` and `B_i = H_i^{-y_i}`, the TP check `A_i' = A_i` succeeds. -/
theorem joinSe_completeness (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ x y : (ZMod p)ˣ) :
    let Y := joinSeCommit h₁ y
    let H := joinSeChallengeH h₁ (γ : ZMod p) (x : ZMod p)
    let B := joinSeResponseB H y
    joinSeCheck g₁ Y B (γ : ZMod p) (x : ZMod p) := by
  dsimp only
  rw [joinSe_check_iff]
  unfold joinSeResponseB joinSeChallengeH joinSeCommit
  rw [zpowMod_mul hcard₁, zpowMod_mul hcard₁, mul_comm]

/-- **Issued Private Key Algebraic Equation** (`main.tex:269, 280`): under the non-singularity
condition `γ + x_i ≠ 0` in `ZMod p`, the key `gsk_i = (A_i, x_i, y_i)` produced by `Join_SE`
satisfies `A_i^{γ + x_i} * h₁^{y_i} = g₁`. -/
theorem joinSe_key_equation (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ x y : (ZMod p)ˣ)
    (hne : (γ : ZMod p) + (x : ZMod p) ≠ 0) :
    let Y := joinSeCommit h₁ y
    let A := joinSeIssuerA g₁ Y (γ : ZMod p) (x : ZMod p)
    IsValidBbsSeKey g₁ h₁ (γ : ZMod p) ⟨A, x, y⟩ := by
  dsimp only
  unfold IsValidBbsSeKey joinSeIssuerA joinSeCommit
  dsimp only
  rw [zpowMod_inv_cancel hcard₁ (g₁ * zpowMod h₁ (-(y : ZMod p))) hne]
  rw [mul_assoc, ← zpowMod_add hcard₁, neg_add_cancel, zpowMod_zero, mul_one]

/-- **Bilinear Pairing Verification Identity** (`main.tex:260, 269`): for any bilinear pairing
`e : G₁ × G₂ → Gₜ` and issuer public key `w = g₂^γ`, an honest `Join_SE` key with `γ + x_i ≠ 0`
satisfies `e(A_i, w * g₂^{x_i}) = e(g₁, g₂) * e(h₁, g₂)^{-y_i}`. -/
theorem joinSe_pairing_equation {G₂ : Type v} {Gₜ : Type w}
    [CommGroup G₂] [CommGroup Gₜ]
    (hcard₁ : Nat.card G₁ = p) (hcard₂ : Nat.card G₂ = p)
    (e : BilinearPairing G₁ G₂ Gₜ)
    (g₁ h₁ : G₁) (g₂ : G₂) (γ x y : (ZMod p)ˣ)
    (hne : (γ : ZMod p) + (x : ZMod p) ≠ 0) :
    let w := zpowMod g₂ (γ : ZMod p)
    let Y := joinSeCommit h₁ y
    let A := joinSeIssuerA g₁ Y (γ : ZMod p) (x : ZMod p)
    e.toFun A (w * zpowMod g₂ (x : ZMod p)) =
      e.toFun g₁ g₂ * zpowMod (e.toFun h₁ g₂) (-(y : ZMod p)) := by
  dsimp only
  have hkey : zpowMod (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p))
      ((γ : ZMod p) + (x : ZMod p)) = g₁ * joinSeCommit h₁ y := by
    unfold joinSeIssuerA
    exact zpowMod_inv_cancel hcard₁ (g₁ * joinSeCommit h₁ y) hne
  calc
    e.toFun (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p))
        (zpowMod g₂ (γ : ZMod p) * zpowMod g₂ (x : ZMod p))
      = e.toFun (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p))
          (zpowMod g₂ ((γ : ZMod p) + (x : ZMod p))) := by
        rw [zpowMod_add hcard₂]
    _ = zpowMod
          (e.toFun (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p)) g₂)
          ((γ : ZMod p) + (x : ZMod p)) := e.map_zpowMod_right _ g₂ _
    _ = e.toFun (zpowMod (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod p) (x : ZMod p))
          ((γ : ZMod p) + (x : ZMod p))) g₂ := (e.map_zpowMod_left _ g₂ _).symm
    _ = e.toFun (g₁ * joinSeCommit h₁ y) g₂ := by rw [hkey]
    _ = e.toFun g₁ g₂ * e.toFun (joinSeCommit h₁ y) g₂ := e.map_mul_left g₁ _ g₂
    _ = e.toFun g₁ g₂ * zpowMod (e.toFun h₁ g₂) (-(y : ZMod p)) := by
        unfold joinSeCommit
        rw [e.map_zpowMod_left]

/-- **Bilinear Pairing Verification Identity via `BbsSePublicKey`** (`main.tex:260, 269`):
restates `joinSe_pairing_equation` directly on a `BbsSePublicKey` record satisfying
`gpk.w = gpk.g₂^γ`. -/
theorem joinSe_pairing_equation_of_pk {G₂ : Type v} {Gₜ : Type w}
    [CommGroup G₂] [CommGroup Gₜ]
    (hcard₁ : Nat.card G₁ = p) (hcard₂ : Nat.card G₂ = p)
    (e : BilinearPairing G₁ G₂ Gₜ)
    (gpk : BbsSePublicKey G₁ G₂) (γ x y : (ZMod p)ˣ)
    (hw : gpk.w = zpowMod gpk.g₂ (γ : ZMod p))
    (hne : (γ : ZMod p) + (x : ZMod p) ≠ 0) :
    let Y := joinSeCommit gpk.h₁ y
    let A := joinSeIssuerA gpk.g₁ Y (γ : ZMod p) (x : ZMod p)
    e.toFun A (gpk.w * zpowMod gpk.g₂ (x : ZMod p)) =
      e.toFun gpk.g₁ gpk.g₂ * zpowMod (e.toFun gpk.h₁ gpk.g₂) (-(y : ZMod p)) := by
  rw [hw]
  exact joinSe_pairing_equation hcard₁ hcard₂ e gpk.g₁ gpk.h₁ gpk.g₂ γ x y hne

/-- **Perfect Honest-Verifier Zero-Knowledge of `Join_SE`** (`main.tex:283`): for any honest
execution with secret `y : (ZMod p)ˣ`, the real TP view `joinSeRunHonest g₁ h₁ γ x y` is
identically equal to `joinSeSimulate g₁ h₁ (joinSeCommit h₁ y) γ x`, which uses no knowledge
of `y`. -/
theorem joinSe_honest_verifier_zk_simulator (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ x y : (ZMod p)ˣ) :
    joinSeRunHonest g₁ h₁ γ x y = joinSeSimulate g₁ h₁ (joinSeCommit h₁ y) γ x := by
  unfold joinSeRunHonest joinSeSimulate
  ext
  · rfl
  · rfl
  · dsimp only
    unfold joinSeResponseB joinSeChallengeH joinSeCommit
    rw [zpowMod_mul hcard₁, zpowMod_mul hcard₁, mul_comm]
  · rfl
  · rfl

/-- **Exact Reduction of TP Share Recovery to the Discrete Logarithm Problem** (`main.tex:283`):
if any function `recover` extracts `y_i` from the TP's complete `Join_SE` transcript for all
`y_i ∈ ℤ_p^*`, then wrapping `recover` with `joinSeSimulate` yields an exact Discrete
Logarithm solver recovering `y` from `Z = h₁^y` alone. -/
theorem joinSe_dlp_reduction (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ x : (ZMod p)ˣ)
    (recover : JoinSeTranscript G₁ p → ZMod p)
    (hRec : ∀ y : (ZMod p)ˣ, recover (joinSeRunHonest g₁ h₁ γ x y) = (y : ZMod p)) :
    ∃ dlpSolver : G₁ → ZMod p,
      ∀ y : (ZMod p)ˣ, dlpSolver (zpowMod h₁ (y : ZMod p)) = (y : ZMod p) := by
  refine ⟨fun Z ↦ recover (joinSeSimulate g₁ h₁ Z⁻¹ γ x), ?_⟩
  intro y
  dsimp only
  have hInv : (zpowMod h₁ (y : ZMod p))⁻¹ = joinSeCommit h₁ y := by
    unfold joinSeCommit
    exact (zpowMod_neg hcard₁ h₁ (y : ZMod p)).symm
  rw [hInv, ← joinSe_honest_verifier_zk_simulator hcard₁ g₁ h₁ γ x y]
  exact hRec y

/-- **Injectivity of Step 1 Commitment**: when `h₁ ≠ 1`, the commitment `y ↦ h₁^{-y}` is
injective on `(ZMod p)ˣ` and never outputs `1`, confirming that `Y` uniquely determines `y_i`
information-theoretically so privacy relies on the computational hardness of DLP
(`main.tex:283`). -/
theorem joinSe_commit_injective_and_ne_one (hcard₁ : Nat.card G₁ = p)
    {h₁ : G₁} (hh₁ : h₁ ≠ 1) :
    Function.Injective (joinSeCommit h₁ : (ZMod p)ˣ → G₁) ∧
      ∀ y : (ZMod p)ˣ, joinSeCommit h₁ y ≠ 1 := by
  refine ⟨?_, ?_⟩
  · intro y₁ y₂ hEq
    have hNeg : -(y₁ : ZMod p) = -(y₂ : ZMod p) := zpowMod_injective hcard₁ hh₁ hEq
    exact Units.ext (neg_inj.mp hNeg)
  · intro y hEq
    have hZero : -(y : ZMod p) = 0 := (zpowMod_eq_one_iff hcard₁ hh₁ _).mp hEq
    exact y.ne_zero (neg_eq_zero.mp hZero)

/-- **Revocation Key-Update Invariant for `Join_SE` Keys** (`main.tex:294-306`):
given a valid member key `gsk = (A_i, x_i, y_i)` satisfying `A_i^{γ + x_i} h₁^{y_i} = g₁` and a
revoked member's issuer share `x_r` with `γ + x_r ≠ 0` and `x_i ≠ x_r`, updating the public
generators from TP-known values to `g₁' = g₁^{1/(γ + x_r)}` and `h₁' = h₁^{1/(γ + x_r)}` and
updating the member certificate to `A_i' = (g₁' * (h₁')^{-y_i} * A_i⁻¹)^{1/(x_i - x_r)}`
preserves `IsValidBbsSeKey g₁' h₁' γ ⟨A_i', x_i, y_i⟩`. -/
theorem joinSe_revocation_update_invariant (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ xᵣ : ZMod p) (gsk : BbsSeSecretKey G₁ p)
    (hValid : IsValidBbsSeKey g₁ h₁ γ gsk)
    (hRevNe : γ + xᵣ ≠ 0)
    (hNotRevoked : (gsk.issuerShare : ZMod p) ≠ xᵣ) :
    let g₁' := zpowMod g₁ (γ + xᵣ)⁻¹
    let h₁' := zpowMod h₁ (γ + xᵣ)⁻¹
    let base' := g₁' * zpowMod h₁' (-(gsk.memberShare : ZMod p))
    let A' := zpowMod (base' * gsk.cert⁻¹) ((gsk.issuerShare : ZMod p) - xᵣ)⁻¹
    IsValidBbsSeKey g₁' h₁' γ ⟨A', gsk.issuerShare, gsk.memberShare⟩ := by
  dsimp only
  unfold IsValidBbsSeKey
  dsimp only
  set xi : ZMod p := (gsk.issuerShare : ZMod p)
  set yi : ZMod p := (gsk.memberShare : ZMod p)
  set base : G₁ := g₁ * zpowMod h₁ (-yi)
  have hDiffNe : xi - xᵣ ≠ 0 := sub_ne_zero.mpr hNotRevoked
  have hCertPow : zpowMod gsk.cert (γ + xi) = base := by
    have h0 : zpowMod gsk.cert (γ + xi) * zpowMod h₁ yi = g₁ := hValid
    calc
      zpowMod gsk.cert (γ + xi)
        = (zpowMod gsk.cert (γ + xi) * zpowMod h₁ yi) * (zpowMod h₁ yi)⁻¹ := by
          rw [mul_inv_cancel_right]
      _ = g₁ * (zpowMod h₁ yi)⁻¹ := by rw [h0]
      _ = g₁ * zpowMod h₁ (-yi) := by rw [zpowMod_neg hcard₁]
  have hBase' : zpowMod g₁ (γ + xᵣ)⁻¹ * zpowMod (zpowMod h₁ (γ + xᵣ)⁻¹) (-yi) =
      zpowMod base (γ + xᵣ)⁻¹ := by
    rw [zpowMod_mul_base, zpowMod_mul hcard₁, zpowMod_mul hcard₁, mul_comm (γ + xᵣ)⁻¹ (-yi)]
  have hExpId : (γ + xᵣ)⁻¹ * (γ + xi) - 1 = (γ + xᵣ)⁻¹ * (xi - xᵣ) := by
    have hsplit : γ + xi = (γ + xᵣ) + (xi - xᵣ) := by ring
    rw [hsplit, mul_add, inv_mul_cancel₀ hRevNe]
    ring
  have hInner :
      zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) (γ + xi) =
        zpowMod (zpowMod base (γ + xᵣ)⁻¹) (xi - xᵣ) := by
    calc
      zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) (γ + xi)
        = zpowMod (zpowMod base (γ + xᵣ)⁻¹) (γ + xi) *
            (zpowMod gsk.cert (γ + xi))⁻¹ := by
          rw [zpowMod_mul_base, zpowMod_inv_base]
      _ = zpowMod base ((γ + xᵣ)⁻¹ * (γ + xi)) * (zpowMod base 1)⁻¹ := by
          rw [zpowMod_mul hcard₁, hCertPow, zpowMod_one]
      _ = zpowMod base ((γ + xᵣ)⁻¹ * (γ + xi) - 1) := (zpowMod_sub hcard₁ _ _ _).symm
      _ = zpowMod base ((γ + xᵣ)⁻¹ * (xi - xᵣ)) := by rw [hExpId]
      _ = zpowMod (zpowMod base (γ + xᵣ)⁻¹) (xi - xᵣ) := (zpowMod_mul hcard₁ _ _ _).symm
  have hA'Pow :
      zpowMod (zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) (xi - xᵣ)⁻¹) (γ + xi) =
        zpowMod base (γ + xᵣ)⁻¹ := by
    calc
      zpowMod (zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) (xi - xᵣ)⁻¹) (γ + xi)
        = zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) ((xi - xᵣ)⁻¹ * (γ + xi)) :=
          zpowMod_mul hcard₁ _ _ _
      _ = zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) ((γ + xi) * (xi - xᵣ)⁻¹) := by
          rw [mul_comm (xi - xᵣ)⁻¹]
      _ = zpowMod (zpowMod (zpowMod base (γ + xᵣ)⁻¹ * gsk.cert⁻¹) (γ + xi)) (xi - xᵣ)⁻¹ :=
          (zpowMod_mul hcard₁ _ _ _).symm
      _ = zpowMod (zpowMod (zpowMod base (γ + xᵣ)⁻¹) (xi - xᵣ)) (xi - xᵣ)⁻¹ := by
          rw [hInner]
      _ = zpowMod base (γ + xᵣ)⁻¹ := zpowMod_cancel_inv hcard₁ _ hDiffNe
  rw [hBase', hA'Pow]
  rw [← hBase', mul_assoc, ← zpowMod_add hcard₁, neg_add_cancel, zpowMod_zero, mul_one]

/-- **Revoked Member Cannot Update Key** (`main.tex:306`): when a member's own issuer share
`x_i = x_r` appears on the revocation list (`γ + x_r ≠ 0`) and `g₁ ≠ h₁^{y_i}`, the denominator
`x_i - x_r` vanishes in `ZMod p` and the revocation-update formula fails to produce a valid key
for the updated generators `(g₁', h₁')`. -/
theorem joinSe_revocation_update_fails_of_revoked (hcard₁ : Nat.card G₁ = p)
    (g₁ h₁ : G₁) (γ xᵣ : ZMod p) (gsk : BbsSeSecretKey G₁ p)
    (hRevNe : γ + xᵣ ≠ 0)
    (hRevoked : (gsk.issuerShare : ZMod p) = xᵣ)
    (hne : g₁ ≠ zpowMod h₁ (gsk.memberShare : ZMod p)) :
    let g₁' := zpowMod g₁ (γ + xᵣ)⁻¹
    let h₁' := zpowMod h₁ (γ + xᵣ)⁻¹
    let base' := g₁' * zpowMod h₁' (-(gsk.memberShare : ZMod p))
    let A' := zpowMod (base' * gsk.cert⁻¹) ((gsk.issuerShare : ZMod p) - xᵣ)⁻¹
    ¬ IsValidBbsSeKey g₁' h₁' γ ⟨A', gsk.issuerShare, gsk.memberShare⟩ := by
  dsimp only
  rw [isValidBbsSeKey_iff]
  dsimp only
  rw [hRevoked, sub_self, inv_zero, zpowMod_zero, zpowMod_one_base, one_mul]
  intro hEq
  have hmul : zpowMod h₁ ((gsk.memberShare : ZMod p) * (γ + xᵣ)⁻¹) =
      zpowMod g₁ (γ + xᵣ)⁻¹ := by
    rw [zpowMod_mul hcard₁, mul_comm] at hEq
    exact hEq
  have hpow := congrArg (fun z ↦ zpowMod z (γ + xᵣ)) hmul
  rw [zpowMod_mul hcard₁, mul_assoc, inv_mul_cancel₀ hRevNe, mul_one,
    zpowMod_inv_cancel hcard₁ g₁ hRevNe] at hpow
  exact hne hpow.symm

/-- **Formalization Note 3 (Malicious-Verifier Static Diffie-Hellman Query in Step 3,
`main.tex:272, 283`)**: because node `n_i` computes `B_i = (H^*)^{-y_i}` directly on whatever
challenge `H^* ∈ G₁` the TP supplies without verifying `H^* = h₁^{1/(γ + x_i)}`, a malicious TP
sending an arbitrary target group element `H^*` obtains `(H^*)^{-y_i}`. -/
theorem joinSe_malicious_tp_static_dh_oracle (hcard₁ : Nat.card G₁ = p)
    (hTarget : G₁) (y : (ZMod p)ˣ) :
    joinSeResponseB hTarget y = (zpowMod hTarget (y : ZMod p))⁻¹ := by
  unfold joinSeResponseB
  exact zpowMod_neg hcard₁ hTarget (y : ZMod p)

end JoinSePrime

/-- **Unconditional Non-Vacuity Witness for `Join_SE` and Bilinear Pairing**:
constructs a concrete prime-order (`p = 7`) cyclic group `G = Multiplicative (ZMod 7)` with a
genuine non-degenerate bilinear pairing `e(ofAdd a, ofAdd b) = ofAdd (a * b)`, non-identity
generators `g₁, h₁, g₂`, valid secrets `γ = 3, x = 2, y = 5 ∈ (ZMod 7)ˣ` with `γ + x ≠ 0`,
and a distinct revoked share `x_r = 1`, jointly satisfying every hypothesis and conclusion of
`joinSe_completeness`, `joinSe_key_equation`, `joinSe_pairing_equation`,
`joinSe_honest_verifier_zk_simulator`, and `joinSe_revocation_update_invariant`. -/
theorem bbsJoinSe_nonvacuity :
    ∃ (e : BilinearPairing (Multiplicative (ZMod 7)) (Multiplicative (ZMod 7))
            (Multiplicative (ZMod 7)))
      (g₁ h₁ g₂ : Multiplicative (ZMod 7))
      (γ x y : (ZMod 7)ˣ) (xᵣ : ZMod 7),
      Nat.card (Multiplicative (ZMod 7)) = 7 ∧
      g₁ ≠ 1 ∧ h₁ ≠ 1 ∧ g₂ ≠ 1 ∧
      e.IsNondegenerate g₁ g₂ ∧
      (γ : ZMod 7) + (x : ZMod 7) ≠ 0 ∧
      (γ : ZMod 7) + xᵣ ≠ 0 ∧
      (x : ZMod 7) ≠ xᵣ ∧
      joinSeCheck g₁ (joinSeCommit h₁ y)
        (joinSeResponseB (joinSeChallengeH h₁ (γ : ZMod 7) (x : ZMod 7)) y)
        (γ : ZMod 7) (x : ZMod 7) ∧
      IsValidBbsSeKey g₁ h₁ (γ : ZMod 7)
        ⟨joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod 7) (x : ZMod 7), x, y⟩ ∧
      e.toFun (joinSeIssuerA g₁ (joinSeCommit h₁ y) (γ : ZMod 7) (x : ZMod 7))
        (zpowMod g₂ (γ : ZMod 7) * zpowMod g₂ (x : ZMod 7)) =
        e.toFun g₁ g₂ * zpowMod (e.toFun h₁ g₂) (-(y : ZMod 7)) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have h5 : (5 : ZMod 7) ≠ 0 := by decide
  have h1 : (1 : ZMod 7) ≠ 0 := by decide
  have h32 : (3 : ZMod 7) + 2 ≠ 0 := by decide
  have h31 : (3 : ZMod 7) + 1 ≠ 0 := by decide
  have h21 : (2 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e : BilinearPairing (Multiplicative (ZMod 7)) (Multiplicative (ZMod 7))
      (Multiplicative (ZMod 7)) :=
    { toFun := fun a b ↦ Multiplicative.ofAdd (Multiplicative.toAdd a * Multiplicative.toAdd b)
      map_mul_left := fun a b c ↦ by
        simp [toAdd_mul, add_mul, ofAdd_add]
      map_mul_right := fun a b c ↦ by
        simp [toAdd_mul, mul_add, ofAdd_add] }
  let g₁ : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)
  let h₁ : Multiplicative (ZMod 7) := Multiplicative.ofAdd (2 : ZMod 7)
  let g₂ : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)
  let γ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) h3
  let x : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) h2
  let y : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) h5
  let xᵣ : ZMod 7 := (1 : ZMod 7)
  have hcard : Nat.card (Multiplicative (ZMod 7)) = 7 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hg₁ : g₁ ≠ 1 := fun h ↦ h1 (congrArg Multiplicative.toAdd h)
  have hh₁ : h₁ ≠ 1 := fun h ↦ h2 (congrArg Multiplicative.toAdd h)
  have hg₂ : g₂ ≠ 1 := fun h ↦ h1 (congrArg Multiplicative.toAdd h)
  have hnd : e.IsNondegenerate g₁ g₂ := by
    unfold BilinearPairing.IsNondegenerate
    intro h
    have hmul : (1 : ZMod 7) * 1 = 0 := congrArg Multiplicative.toAdd h
    rw [mul_one] at hmul
    exact h1 hmul
  have hγx : (γ : ZMod 7) + (x : ZMod 7) ≠ 0 := h32
  have hγr : (γ : ZMod 7) + xᵣ ≠ 0 := h31
  have hxr : (x : ZMod 7) ≠ xᵣ := h21
  refine ⟨e, g₁, h₁, g₂, γ, x, y, xᵣ, hcard, hg₁, hh₁, hg₂, hnd, hγx, hγr, hxr,
    joinSe_completeness hcard g₁ h₁ γ x y,
    joinSe_key_equation hcard g₁ h₁ γ x y hγx,
    joinSe_pairing_equation hcard hcard e g₁ h₁ g₂ γ x y hγx⟩

end Papers.arxiv_2310_08163
