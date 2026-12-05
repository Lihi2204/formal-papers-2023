module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Hyperquadrant Visible Point Vector Studies

This module formalizes the geometric and Dirichlet visible point vector (VPV) hyperquadrant
identities from Section 9 (Studies 1–8) of Geoffrey B. Campbell's paper *"Visible Point Vector
Partition Identities for Hyperpyramid Lattices"* (`arXiv:2309.16094`), in Lean with standard
Lean axioms.

## Main declarations

* `PosHalfOpenVPV`, `PosAllVPV`: primitive VPV lattice sets in the half-open and strictly
  positive hyperquadrants.
* `study8_geom`, `study8_zeta`: the general `n`-dimensional half-open geometric VPV sum and
  strictly positive `n`-dimensional Dirichlet/zeta-quotient VPV identity.
* `study1_upperWedge_sharp`, `study1_upperWedge`, `study1_posHalfOpen2D`: 2D geometric VPV
  identities over the upper wedge `0 ≤ a < b` and half-open quadrant `a ≥ 0, b ≥ 1`.
* `study2_posPairVPV`, `study2_strictUpperPair_relation`, `study2_strictUpperPair_diag`: 2D
  strictly positive Dirichlet VPV identity and upper-wedge reflection relation.
* `study3_pow3_pow2_posHalfOpen`, `study3_pow3_pow2_upperWedge`, `study3_diagonal_z`,
  `study3_y_one`, `study3_sin_sq_diag`, `study3_sin_sq_y_one`, `study3_tan_sq_diag`,
  `study3_tan_sq_y_one`: specializations of the 2D geometric VPV series.
* `riemannZeta_eight`, `study4_eval_2_2`, `study4_eval_2_3`, `study4_eval_3_5`: exact
  evaluations of the 2D coprime Dirichlet sums at `(2, 2)`, `(2, 3)`, and `(3, 5)`.
* `study5_geom`, `study5_zeta`, `study6_geom`, `study6_zeta`, `study7_geom`, `study7_zeta`:
  explicit 3D, 4D, and 5D specializations.

## Source correspondence

* Study 1 (`\eqref{21.37a}`): `study1_upperWedge_sharp`, `study1_upperWedge`, `study1_posHalfOpen2D`
* Study 2 (`\eqref{21.37a1}`): `study2_posPairVPV`, `study2_strictUpperPair_relation`,
  `study2_strictUpperPair_diag`
* Study 3: `study3_pow3_pow2_posHalfOpen`, `study3_pow3_pow2_upperWedge`,
  `study3_pow3_pow2_upperWedge_expand`, `study3_diagonal_z`, `study3_y_one`,
  `study3_sin_sq_diag`, `study3_sin_sq_y_one`, `study3_sin_sq_geom`, `study3_tan_sq_diag`,
  `study3_tan_sq_y_one`
* Study 4: `study4_eval_2_2_complex`, `study4_eval_2_2`, `study4_eval_2_3_complex`,
  `study4_eval_2_3`, `study4_eval_3_5_complex`, `study4_eval_3_5`
* Study 5 (`\eqref{21.37b}`, `\eqref{21.37b1}`): `study5_geom`, `study5_zeta`
* Study 6 (`\eqref{21.37c}`, `\eqref{21.37c1}`): `study6_geom`, `study6_zeta`
* Study 7 (`\eqref{21.37d}`, `\eqref{21.37d1}`): `study7_geom`, `study7_zeta`
* Study 8 (`\eqref{21.37e}`, `\eqref{21.37d1r}`): `study8_geom`, `study8_zeta`

## Formalization Notes

* Study 1 (`\eqref{21.37a}`): the source prints `0 ≤ a < b ≤ 1` (restricting to `(0, 1)`) where
  the proof and closed form `z / ((1 - z)(1 - y z))` require `0 ≤ a < b`.
* Study 2 (`\eqref{21.37a1}`): the source prints `1 ≤ a < b ≤ 2` where the closed form
  `ζ(y) ζ(z) / ζ(y + z)` requires `a, b ≥ 1`.
* Study 3: the first identity omits exponents `a, b` on `3, 2` and pairs the `0 ≤ a < b` index
  set with the unrestricted `a ≥ 0, b ≥ 1` expansion `2^{-n} / ((1 - 3^{-n})(1 - 2^{-n}))`;
  the second identity evaluates `z^{a+b} / (1 - z^{a+b})` (whose true sum is
  `z / ((1 - z)(1 - z^2))`) to `z / (1 - z)^2` (the true sum of `z^b / (1 - z^b)` at `y = 1`);
  the third identity writes `∑ tan^{2(a+b)}(θ) = 1 / cos^2(θ)`. Both true forms are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open scoped Topology Real

/-! ### Lattice sets, cones, and primitive VPV factorizations -/

/-- The set of primitive visible point vectors in the half-open `(n + 1)`-dimensional hyperquadrant
`a_0, ..., a_{n-1} ≥ 0`, `a_n ≥ 1`, with `gcd = 1`. -/
def PosHalfOpenVPV (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {a | Finset.univ.gcd a = 1 ∧ 1 ≤ a (Fin.last n)}

/-- The half-open `(n + 1)`-dimensional hyperquadrant cone `a_0, ..., a_{n-1} ≥ 0`, `a_n ≥ 1`. -/
def PosHalfOpenCone (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {a | 1 ≤ a (Fin.last n)}

/-- The set of primitive visible point vectors in the strictly positive `n`-dimensional
hyperquadrant `a_i ≥ 1` with `gcd = 1`. -/
def PosAllVPV (n : ℕ) : Set (Fin n → ℕ) :=
  {a | (∀ i, 1 ≤ a i) ∧ Finset.univ.gcd a = 1}

/-- The strictly positive `n`-dimensional hyperquadrant cone `a_i ≥ 1`. -/
def PosAllCone (n : ℕ) : Set (Fin n → ℕ) :=
  {a | ∀ i, 1 ≤ a i}

/-- Coprime pairs `(a, b)` in the 2D upper wedge `0 ≤ a < b`. -/
def UpperWedgeVPV : Set (ℕ × ℕ) :=
  {p | p.1 < p.2 ∧ Nat.Coprime p.1 p.2}

/-- Lattice pairs `(a, b)` in the 2D upper wedge `0 ≤ a < b`. -/
def UpperWedgeCone : Set (ℕ × ℕ) :=
  {p | p.1 < p.2}

/-- Coprime pairs `(a, b)` in the 2D half-open first quadrant `a ≥ 0, b ≥ 1`. -/
def PosHalfOpenPairVPV : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2}

/-- Coprime pairs `(a, b)` in the strictly positive 2D quadrant `a ≥ 1, b ≥ 1`. -/
def PosPairVPV : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2}

/-- Strictly positive coprime pairs `(a, b)` with `1 ≤ a < b`. -/
def StrictUpperPairVPV : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2}

/-- Coprime triples `(a, b, c)` in the half-open 3D octant `a, b ≥ 0, c ≥ 1`. -/
def PosTripleHalfOpenVPV : Set (ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.2.2 ∧ Finset.univ.gcd ![p.1, p.2.1, p.2.2] = 1}

/-- Coprime triples `(a, b, c)` in the strictly positive 3D octant `a, b, c ≥ 1`. -/
def PosTripleVPV : Set (ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Finset.univ.gcd ![p.1, p.2.1, p.2.2] = 1}

/-- Coprime quadruples `(a, b, c, d)` in the half-open 4D hyperquadrant `a, b, c ≥ 0, d ≥ 1`. -/
def PosQuadHalfOpenVPV : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.2.2.2 ∧ Finset.univ.gcd ![p.1, p.2.1, p.2.2.1, p.2.2.2] = 1}

/-- Coprime quadruples `(a, b, c, d)` in the strictly positive 4D hyperquadrant. -/
def PosQuadVPV : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2 ∧
    Finset.univ.gcd ![p.1, p.2.1, p.2.2.1, p.2.2.2] = 1}

/-- Coprime quintuples `(a, b, c, d, e)` in the half-open 5D hyperquadrant. -/
def PosQuintHalfOpenVPV : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.2.2.2.2 ∧ Finset.univ.gcd ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] = 1}

/-- Coprime quintuples `(a, b, c, d, e)` in the strictly positive 5D hyperquadrant. -/
def PosQuintVPV : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧ 1 ≤ p.2.2.2.2 ∧
    Finset.univ.gcd ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] = 1}

@[simp]
theorem mem_posHalfOpenVPV_iff {n : ℕ} {a : Fin (n + 1) → ℕ} :
    a ∈ PosHalfOpenVPV n ↔ Finset.univ.gcd a = 1 ∧ 1 ≤ a (Fin.last n) :=
  Iff.rfl

@[simp]
theorem mem_posAllVPV_iff {n : ℕ} {a : Fin n → ℕ} :
    a ∈ PosAllVPV n ↔ (∀ i, 1 ≤ a i) ∧ Finset.univ.gcd a = 1 :=
  Iff.rfl

@[simp]
theorem mem_upperWedgeVPV_iff {p : ℕ × ℕ} :
    p ∈ UpperWedgeVPV ↔ p.1 < p.2 ∧ Nat.Coprime p.1 p.2 :=
  Iff.rfl

@[simp]
theorem mem_posPairVPV_iff {p : ℕ × ℕ} :
    p ∈ PosPairVPV ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 :=
  Iff.rfl

private lemma finset_gcd_succ {n : ℕ} (f : Fin (n + 1) → ℕ) :
    Finset.univ.gcd f = Nat.gcd (f 0) (Finset.univ.gcd (Fin.tail f)) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.dvd_gcd fun i _ ↦ ?_)
    exact Finset.gcd_dvd (Finset.mem_univ i.succ)
  · refine Finset.dvd_gcd fun j _ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private lemma finset_gcd_fin_zero (f : Fin 0 → ℕ) : Finset.univ.gcd f = 0 := by
  simp [Finset.univ_eq_empty]

theorem finset_gcd_vec2 (a b : ℕ) : Finset.univ.gcd ![a, b] = Nat.gcd a b := by
  rw [finset_gcd_succ]
  change Nat.gcd a (Finset.univ.gcd ![b]) = Nat.gcd a b
  rw [finset_gcd_succ]
  change Nat.gcd a (Nat.gcd b (Finset.univ.gcd ![])) = Nat.gcd a b
  rw [finset_gcd_fin_zero, Nat.gcd_zero_right]

theorem finset_gcd_vec3 (a b c : ℕ) :
    Finset.univ.gcd ![a, b, c] = Nat.gcd a (Nat.gcd b c) := by
  rw [finset_gcd_succ]
  change Nat.gcd a (Finset.univ.gcd ![b, c]) = Nat.gcd a (Nat.gcd b c)
  rw [finset_gcd_vec2]

theorem finset_gcd_vec4 (a b c d : ℕ) :
    Finset.univ.gcd ![a, b, c, d] = Nat.gcd a (Nat.gcd b (Nat.gcd c d)) := by
  rw [finset_gcd_succ]
  change Nat.gcd a (Finset.univ.gcd ![b, c, d]) = Nat.gcd a (Nat.gcd b (Nat.gcd c d))
  rw [finset_gcd_vec3]

theorem finset_gcd_vec5 (a b c d e : ℕ) :
    Finset.univ.gcd ![a, b, c, d, e] =
      Nat.gcd a (Nat.gcd b (Nat.gcd c (Nat.gcd d e))) := by
  rw [finset_gcd_succ]
  change Nat.gcd a (Finset.univ.gcd ![b, c, d, e]) = _
  rw [finset_gcd_vec4]

private lemma gcd_mul_const_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ℕ) :
    s.gcd (fun i ↦ h * f i) = h * s.gcd f := by
  simpa using Finset.gcd_mul_left (s := s) (f := f) (a := h)

lemma nat_div_pos_of_dvd {a d : ℕ} (ha : 0 < a) (hd : d ∣ a) : 0 < a / d := by
  rcases hd with ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp at ha
  · rw [Nat.mul_div_cancel_left _ hd0]
    exact Nat.pos_of_mul_pos_left ha

/-- Unique primitive factorization `b = h • v` in the half-open `(n + 1)`-dimensional hyperquadrant.
-/
def posHalfOpenEquiv (n : ℕ) : PosHalfOpenVPV n × ℕ+ ≃ PosHalfOpenCone n where
  toFun p := ⟨fun i ↦ (p.2 : ℕ) * p.1.1 i, by
    change 1 ≤ (p.2 : ℕ) * p.1.1 (Fin.last n)
    exact Right.one_le_mul p.2.pos p.1.2.2⟩
  invFun b :=
    let d := Finset.univ.gcd b.1
    have hb_last : b.1 (Fin.last n) ≠ 0 := Nat.ne_of_gt b.2
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
      hb_last (Finset.gcd_eq_zero_iff.mp h0 (Fin.last n) (Finset.mem_univ _))
    ⟨⟨fun i ↦ b.1 i / d, by
      refine ⟨Finset.gcd_div_eq_one (Finset.mem_univ (Fin.last n)) hb_last, ?_⟩
      exact nat_div_pos_of_dvd b.2 (Finset.gcd_dvd (Finset.mem_univ (Fin.last n)))⟩,
      ⟨d, hd_pos⟩⟩
  left_inv p := by
    rcases p with ⟨⟨v, hv1, hv2⟩, h⟩
    have hgcd : Finset.univ.gcd (fun i ↦ (h : ℕ) * v i) = (h : ℕ) := by
      rw [gcd_mul_const_nat, hv1, mul_one]
    ext1
    · ext i
      dsimp only
      rw [hgcd, Nat.mul_div_cancel_left _ h.pos]
    · apply PNat.coe_injective
      exact hgcd
  right_inv b := by
    ext i
    exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))

/-- Splitting the last coordinate of `PosHalfOpenCone n` gives `(Fin n → ℕ) × ℕ`. -/
def posHalfOpenConeEquiv (n : ℕ) : (Fin n → ℕ) × ℕ ≃ PosHalfOpenCone n where
  toFun p := ⟨Fin.snoc p.1 (p.2 + 1), by simp [PosHalfOpenCone, Fin.snoc_last]⟩
  invFun b := (Fin.init b.1, b.1 (Fin.last n) - 1)
  left_inv p := by
    ext1
    · ext i
      simp [Fin.init_def]
    · simp [Fin.snoc_last]
  right_inv b := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using Nat.sub_add_cancel b.2
    · simp [Fin.snoc_castSucc, Fin.init_def]

/-- Unique primitive factorization `b = h • v` in the strictly positive `n`-dimensional
hyperquadrant (`n ≥ 1`). -/
def posAllEquiv {n : ℕ} (hn : 1 ≤ n) : ℕ+ × PosAllVPV n ≃ PosAllCone n where
  toFun p := ⟨fun i ↦ (p.1 : ℕ) * p.2.1 i, fun i ↦ Right.one_le_mul p.1.pos (p.2.2.1 i)⟩
  invFun b :=
    let i₀ : Fin n := ⟨0, hn⟩
    let d := Finset.univ.gcd b.1
    have hb0 : b.1 i₀ ≠ 0 := Nat.ne_of_gt (b.2 i₀)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
      hb0 (Finset.gcd_eq_zero_iff.mp h0 i₀ (Finset.mem_univ _))
    ⟨⟨d, hd_pos⟩, ⟨fun i ↦ b.1 i / d,
      ⟨fun i ↦ nat_div_pos_of_dvd (b.2 i) (Finset.gcd_dvd (Finset.mem_univ i)),
        Finset.gcd_div_eq_one (Finset.mem_univ i₀) hb0⟩⟩⟩
  left_inv p := by
    rcases p with ⟨h, ⟨v, hv1, hv2⟩⟩
    have hgcd : Finset.univ.gcd (fun i ↦ (h : ℕ) * v i) = (h : ℕ) := by
      rw [gcd_mul_const_nat, hv2, mul_one]
    ext1
    · apply PNat.coe_injective
      exact hgcd
    · ext i
      dsimp only
      rw [hgcd, Nat.mul_div_cancel_left _ h.pos]
  right_inv b := by
    ext i
    exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))

/-- Shifting positive coordinates by `1` identifies `Fin n → ℕ` with `PosAllCone n`. -/
def posAllConeEquiv (n : ℕ) : (Fin n → ℕ) ≃ PosAllCone n where
  toFun g := ⟨fun i ↦ g i + 1, fun _ ↦ Nat.succ_pos _⟩
  invFun b i := b.1 i - 1
  left_inv g := by ext i; simp
  right_inv b := by ext i; exact Nat.sub_add_cancel (b.2 i)

/-- Unique primitive factorization in the 2D upper wedge `0 ≤ a < b`. -/
def upperWedgeEquiv : UpperWedgeVPV × ℕ+ ≃ UpperWedgeCone where
  toFun p := ⟨((p.2 : ℕ) * p.1.1.1, (p.2 : ℕ) * p.1.1.2),
    Nat.mul_lt_mul_of_pos_left p.1.2.1 p.2.pos⟩
  invFun b :=
    let d := Nat.gcd b.1.1 b.1.2
    have hb2_pos : 0 < b.1.2 := lt_of_le_of_lt (Nat.zero_le _) b.2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hb2_pos
    ⟨⟨(b.1.1 / d, b.1.2 / d),
      ⟨Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right _ _) b.2,
        Nat.coprime_div_gcd_div_gcd hd_pos⟩⟩, ⟨d, hd_pos⟩⟩
  left_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, hab, hcop⟩, h⟩
    have hgcd : Nat.gcd ((h : ℕ) * a) ((h : ℕ) * b) = (h : ℕ) := by
      rw [Nat.gcd_mul_left, hcop, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext <;> dsimp only <;> rw [hgcd, Nat.mul_div_cancel_left _ h.pos]
    · apply PNat.coe_injective
      exact hgcd
  right_inv b := by
    ext1
    ext1
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- Parameterizing `UpperWedgeCone = {(a, b) | a < b}` by `(a, b - a - 1) : ℕ × ℕ`. -/
def upperWedgeConeEquiv : ℕ × ℕ ≃ UpperWedgeCone where
  toFun p := ⟨(p.1, p.1 + 1 + p.2), by change p.1 < p.1 + 1 + p.2; omega⟩
  invFun b := (b.1.1, b.1.2 - b.1.1 - 1)
  left_inv p := Prod.ext rfl (by dsimp only; omega)
  right_inv b := by
    rcases b with ⟨⟨a, c⟩, h⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    change a + 1 + (c - a - 1) = c
    have hac : a < c := h
    omega

/-! ### Infinite-product and geometric-series summation tools -/

private def finTupleSuccEquiv (m : ℕ) : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) where
  toFun p := Fin.snoc p.1 p.2
  invFun b := (Fin.init b, b (Fin.last m))
  left_inv p := by
    ext1
    · ext i; simp [Fin.init_def]
    · simp [Fin.snoc_last]
  right_inv b := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init_def]

private lemma summable_norm_fin_pi_prod {m : ℕ} (f : Fin m → ℕ → ℂ)
    (hf : ∀ i, Summable fun k ↦ ‖f i k‖) :
    Summable fun b : Fin m → ℕ ↦ ‖∏ i, f i (b i)‖ := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    have hmul : Summable fun p : (Fin m → ℕ) × ℕ ↦
        ‖∏ j : Fin m, f j.castSucc (p.1 j)‖ * ‖f (Fin.last m) p.2‖ :=
      (ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)).mul_of_nonneg (hf (Fin.last m))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine (finTupleSuccEquiv m).summable_iff.mp ?_
    refine hmul.congr fun p ↦ ?_
    simp [finTupleSuccEquiv, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma tsum_fin_pi_prod {m : ℕ} (f : Fin m → ℕ → ℂ)
    (hf : ∀ i, Summable fun k ↦ ‖f i k‖) :
    (∑' b : Fin m → ℕ, ∏ i, f i (b i)) = ∏ i, ∑' k : ℕ, f i k := by
  induction m with
  | zero => simp [Finset.univ_eq_empty]
  | succ m ih =>
    have hnorm := summable_norm_fin_pi_prod (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    rw [← (finTupleSuccEquiv m).tsum_eq]
    have hprod : (∑' p : (Fin m → ℕ) × ℕ,
        ∏ i : Fin (m + 1), f i (finTupleSuccEquiv m p i)) =
        ∑' p : (Fin m → ℕ) × ℕ,
          (∏ j : Fin m, f j.castSucc (p.1 j)) * f (Fin.last m) p.2 := by
      refine tsum_congr fun p ↦ ?_
      simp [finTupleSuccEquiv, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod, ← tsum_mul_tsum_of_summable_norm hnorm (hf (Fin.last m)),
      ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc), Fin.prod_univ_castSucc]

private lemma hasSum_pnat_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun h : ℕ+ ↦ w ^ (h : ℕ)) (w / (1 - w)) := by
  have h1 : HasSum (fun n : ℕ ↦ w ^ (n + 1)) (w * (1 - w)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hw).mul_left w
  rw [div_eq_mul_inv]
  have h2 := Equiv.pnatEquivNat.hasSum_iff.mpr (by simpa [PNat.natPred_add_one] using h1)
  refine h2.congr_fun fun h ↦ ?_
  simp [PNat.natPred_add_one]

private lemma prod_cpow_eq_cpow_sum {ι : Type*} (s : Finset ι) {x : ℂ} (hx : x ≠ 0)
    (g : ι → ℂ) : (∏ i ∈ s, x ^ g i) = x ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Complex.cpow_add _ _ hx]

private lemma norm_prod_pow_lt_one {n : ℕ} {q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ < 1)
    {a : Fin (n + 1) → ℕ} (ha : 1 ≤ a (Fin.last n)) :
    ‖∏ i, q i ^ a i‖ < 1 := by
  rw [norm_prod, Fin.prod_univ_castSucc]
  have hle1 : (∏ j : Fin n, ‖q j.castSucc ^ a j.castSucc‖) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq j.castSucc).le
  have hle2 : ‖q (Fin.last n) ^ a (Fin.last n)‖ ≤ ‖q (Fin.last n)‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (hq (Fin.last n)).le (Nat.ne_of_gt ha)
  calc
    (∏ j : Fin n, ‖q j.castSucc ^ a j.castSucc‖) * ‖q (Fin.last n) ^ a (Fin.last n)‖
        ≤ 1 * ‖q (Fin.last n)‖ := by gcongr
    _ = ‖q (Fin.last n)‖ := one_mul _
    _ < 1 := hq (Fin.last n)

/-! ### Study 8: General n-dimensional hyperquadrant sums -/

/-- Summability of the half-open `(n + 1)`-dimensional geometric VPV series (`Study 8`). -/
theorem summable_posHalfOpenVPV_geom {n : ℕ} {q : Fin (n + 1) → ℂ}
    (hq : ∀ i, ‖q i‖ < 1) :
    Summable fun a : PosHalfOpenVPV n ↦ (∏ i, q i ^ (a.1 i)) / (1 - ∏ i, q i ^ (a.1 i)) := by
  have hnorm_all : Summable fun b : Fin (n + 1) → ℕ ↦ ‖∏ i, q i ^ b i‖ :=
    summable_norm_fin_pi_prod (fun i k ↦ q i ^ k) fun i ↦ by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (q i)) (hq i)
  have hcone : Summable fun b : PosHalfOpenCone n ↦ ∏ i, q i ^ (b.1 i) :=
    (hnorm_all.subtype _).of_norm
  have hprod : Summable fun p : PosHalfOpenVPV n × ℕ+ ↦
      (∏ i, q i ^ (p.1.1 i)) ^ (p.2 : ℕ) := by
    refine ((posHalfOpenEquiv n).summable_iff.mpr hcone).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, posHalfOpenEquiv, Equiv.coe_fn_mk]
    simp_rw [mul_comm (p.2 : ℕ) _, pow_mul, ← Finset.prod_pow]
  have hsum_a : ∀ a : PosHalfOpenVPV n,
      (∏ i, q i ^ (a.1 i)) / (1 - ∏ i, q i ^ (a.1 i)) =
        ∑' h : ℕ+, (∏ i, q i ^ (a.1 i)) ^ (h : ℕ) := fun a ↦
    (hasSum_pnat_pow (norm_prod_pow_lt_one hq a.2.2)).tsum_eq.symm
  simp_rw [hsum_a]
  exact hprod.prod

/-- **Study 8 (geometric hyperquadrant VPV sum)**: for `‖q_i‖ < 1`, the sum over all primitive
vectors `(a_0, ..., a_{n-1} ≥ 0, a_n ≥ 1, gcd = 1)` of `(∏ q_i^{a_i}) / (1 - ∏ q_i^{a_i})`
equals `q_n / ∏ (1 - q_i)`. -/
theorem study8_geom {n : ℕ} {q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ < 1) :
    (∑' a : PosHalfOpenVPV n, (∏ i, q i ^ (a.1 i)) / (1 - ∏ i, q i ^ (a.1 i))) =
      q (Fin.last n) / ∏ i, (1 - q i) := by
  have hnorm_all : Summable fun b : Fin (n + 1) → ℕ ↦ ‖∏ i, q i ^ b i‖ :=
    summable_norm_fin_pi_prod (fun i k ↦ q i ^ k) fun i ↦ by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (q i)) (hq i)
  have hcone_summ : Summable fun b : PosHalfOpenCone n ↦ ∏ i, q i ^ (b.1 i) :=
    (hnorm_all.subtype _).of_norm
  have hcone_eval : (∑' b : PosHalfOpenCone n, ∏ i, q i ^ (b.1 i)) =
      q (Fin.last n) / ∏ i, (1 - q i) := by
    rw [← (posHalfOpenConeEquiv n).tsum_eq]
    have hsnoc : (∑' p : (Fin n → ℕ) × ℕ,
        ∏ i : Fin (n + 1), q i ^ ((posHalfOpenConeEquiv n p).1 i)) =
        ∑' p : (Fin n → ℕ) × ℕ,
          (∏ j : Fin n, q j.castSucc ^ (p.1 j)) *
            (q (Fin.last n) * q (Fin.last n) ^ p.2) := by
      refine tsum_congr fun p ↦ ?_
      simp [posHalfOpenConeEquiv, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        pow_succ']
    have hnorm_init : Summable fun g : Fin n → ℕ ↦ ‖∏ j : Fin n, q j.castSucc ^ g j‖ :=
      summable_norm_fin_pi_prod (fun j k ↦ q j.castSucc ^ k) fun j ↦ by
        simpa [norm_pow] using
          summable_geometric_of_lt_one (norm_nonneg (q j.castSucc)) (hq j.castSucc)
    have hnorm_last : Summable fun k : ℕ ↦ ‖q (Fin.last n) * q (Fin.last n) ^ k‖ := by
      simpa [norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg (q (Fin.last n))) (hq (Fin.last n))).mul_left
          ‖q (Fin.last n)‖
    rw [hsnoc, ← tsum_mul_tsum_of_summable_norm hnorm_init hnorm_last]
    have hinit_val : (∑' g : Fin n → ℕ, ∏ j : Fin n, q j.castSucc ^ g j) =
        ∏ j : Fin n, (1 - q j.castSucc)⁻¹ := by
      rw [tsum_fin_pi_prod (fun j k ↦ q j.castSucc ^ k) fun j ↦ by
        simpa [norm_pow] using
          summable_geometric_of_lt_one (norm_nonneg (q j.castSucc)) (hq j.castSucc)]
      refine Finset.prod_congr rfl fun j _ ↦ tsum_geometric_of_norm_lt_one (hq j.castSucc)
    have hlast_val : (∑' k : ℕ, q (Fin.last n) * q (Fin.last n) ^ k) =
        q (Fin.last n) * (1 - q (Fin.last n))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (hq (Fin.last n))]
    rw [hinit_val, hlast_val, div_eq_mul_inv, Fin.prod_univ_castSucc, mul_inv,
      Finset.prod_inv_distrib]
    ring
  rw [← hcone_eval, ← (posHalfOpenEquiv n).tsum_eq]
  have hprod_summ : Summable fun p : PosHalfOpenVPV n × ℕ+ ↦
      (∏ i, q i ^ (p.1.1 i)) ^ (p.2 : ℕ) := by
    refine ((posHalfOpenEquiv n).summable_iff.mpr hcone_summ).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, posHalfOpenEquiv, Equiv.coe_fn_mk]
    simp_rw [mul_comm (p.2 : ℕ) _, pow_mul, ← Finset.prod_pow]
  have heq : (∑' p : PosHalfOpenVPV n × ℕ+,
      ∏ i, q i ^ ((posHalfOpenEquiv n p).1 i)) =
      ∑' p : PosHalfOpenVPV n × ℕ+, (∏ i, q i ^ (p.1.1 i)) ^ (p.2 : ℕ) := by
    refine tsum_congr fun p ↦ ?_
    dsimp only [posHalfOpenEquiv, Equiv.coe_fn_mk]
    simp_rw [mul_comm (p.2 : ℕ) _, pow_mul, ← Finset.prod_pow]
  rw [heq]
  have hprod_split : (∑' p : PosHalfOpenVPV n × ℕ+, (∏ i, q i ^ (p.1.1 i)) ^ (p.2 : ℕ)) =
      ∑' a : PosHalfOpenVPV n, ∑' h : ℕ+, (∏ i, q i ^ (a.1 i)) ^ (h : ℕ) :=
    hprod_summ.tsum_prod' (fun b ↦ hprod_summ.prod_factor b)
  rw [hprod_split]
  refine tsum_congr fun a ↦ ?_
  exact (hasSum_pnat_pow (norm_prod_pow_lt_one hq a.2.2)).tsum_eq.symm

/-- Absolute summability of the strictly positive `n`-dimensional Dirichlet VPV series. -/
theorem summable_norm_posAllVPV_cpow {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i, 1 < (s i).re) :
    Summable fun a : PosAllVPV n ↦ ‖∏ i, (a.1 i : ℂ) ^ (-s i)‖ := by
  have hnorm_all : Summable fun k : Fin n → ℕ ↦ ‖∏ i, ((k i + 1 : ℕ) : ℂ) ^ (-s i)‖ :=
    summable_norm_fin_pi_prod (fun i k ↦ ((k + 1 : ℕ) : ℂ) ^ (-s i)) fun i ↦ by
      have h1 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (s i).re :=
        Real.summable_one_div_nat_rpow.mpr (hs i)
      refine (h1.comp_injective Nat.succ_injective).congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg _), one_div]
  let inc : PosAllVPV n → Fin n → ℕ := fun a i ↦ a.1 i - 1
  have hinc : Function.Injective inc := by
    intro a b hab
    ext i
    have hi : a.1 i - 1 = b.1 i - 1 := congrFun hab i
    have ha : 1 ≤ a.1 i := a.2.1 i
    have hb : 1 ≤ b.1 i := b.2.1 i
    omega
  refine (hnorm_all.comp_injective hinc).congr fun a ↦ ?_
  dsimp only [Function.comp_apply, inc]
  refine congrArg norm (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Nat.sub_add_cancel (a.2.1 i)]

/-- Summability of the strictly positive `n`-dimensional Dirichlet VPV series. -/
theorem summable_posAllVPV_cpow {n : ℕ} {s : Fin n → ℂ} (hs : ∀ i, 1 < (s i).re) :
    Summable fun a : PosAllVPV n ↦ ∏ i, (a.1 i : ℂ) ^ (-s i) :=
  (summable_norm_posAllVPV_cpow hs).of_norm

private lemma tsum_pnat_cpow_neg {z : ℂ} (hz : 1 < z.re) :
    (∑' h : ℕ+, (h : ℂ) ^ (-z)) = riemannZeta z := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
  refine Equiv.pnatEquivNat.symm.tsum_eq (fun h : ℕ+ ↦ (h : ℂ) ^ (-z)) |>.symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  simp [Complex.cpow_neg, Equiv.pnatEquivNat]

/-- **Study 8 (strictly positive `n`-D Dirichlet VPV identity)**: for `n ≥ 1` and
`∀ i, 1 < (s i).re`, the sum over all strictly positive primitive vectors `a : Fin n → ℕ`
with `a_i ≥ 1` and `gcd = 1` of `∏ a_i^{-s_i}` equals `(∏ ζ(s_i)) / ζ(∑ s_i)`. -/
theorem study8_zeta {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℂ} (hs : ∀ i, 1 < (s i).re) :
    (∑' a : PosAllVPV n, ∏ i, (a.1 i : ℂ) ^ (-s i)) =
      (∏ i, riemannZeta (s i)) / riemannZeta (∑ i, s i) := by
  have hsum_re : 1 < (∑ i : Fin n, s i).re := by
    rw [Complex.re_sum]
    have hle : (s ⟨0, hn⟩).re ≤ ∑ i : Fin n, (s i).re :=
      Finset.single_le_sum (fun i _ ↦ (zero_lt_one.trans (hs i)).le) (Finset.mem_univ _)
    exact (hs ⟨0, hn⟩).trans_le hle
  have hzeta_ne : riemannZeta (∑ i, s i) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hsum_re
  have hnorm_all : Summable fun k : Fin n → ℕ ↦ ‖∏ i, ((k i + 1 : ℕ) : ℂ) ^ (-s i)‖ :=
    summable_norm_fin_pi_prod (fun i k ↦ ((k + 1 : ℕ) : ℂ) ^ (-s i)) fun i ↦ by
      have h1 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (s i).re :=
        Real.summable_one_div_nat_rpow.mpr (hs i)
      refine (h1.comp_injective Nat.succ_injective).congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hcone_norm : Summable fun b : PosAllCone n ↦ ‖∏ i, (b.1 i : ℂ) ^ (-s i)‖ := by
    let inc : PosAllCone n → Fin n → ℕ := fun b i ↦ b.1 i - 1
    have hinc : Function.Injective inc := by
      intro a b hab
      ext i
      have hi : a.1 i - 1 = b.1 i - 1 := congrFun hab i
      have ha : 1 ≤ a.1 i := a.2 i
      have hb : 1 ≤ b.1 i := b.2 i
      omega
    refine (hnorm_all.comp_injective hinc).congr fun b ↦ ?_
    dsimp only [Function.comp_apply, inc]
    refine congrArg norm (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [Nat.sub_add_cancel (b.2 i)]
  have hcone_summ : Summable fun b : PosAllCone n ↦ ∏ i, (b.1 i : ℂ) ^ (-s i) :=
    hcone_norm.of_norm
  have hcone_eval : (∑' b : PosAllCone n, ∏ i, (b.1 i : ℂ) ^ (-s i)) = ∏ i, riemannZeta (s i) := by
    rw [← (posAllConeEquiv n).tsum_eq]
    have hshift : (∑' k : Fin n → ℕ, ∏ i, ((posAllConeEquiv n k).1 i : ℂ) ^ (-s i)) =
        ∏ i, ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-s i) := by
      simpa [posAllConeEquiv] using
        tsum_fin_pi_prod (fun i m ↦ ((m + 1 : ℕ) : ℂ) ^ (-s i)) fun i ↦ by
          have h1 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ (s i).re :=
            Real.summable_one_div_nat_rpow.mpr (hs i)
          refine (h1.comp_injective Nat.succ_injective).congr fun m ↦ ?_
          dsimp only [Function.comp_def]
          rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), Complex.neg_re,
            Real.rpow_neg (Nat.cast_nonneg _), one_div]
    rw [hshift]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (hs i)]
    refine tsum_congr fun m ↦ ?_
    simp [Complex.cpow_neg]
  have hsplit : ∀ (h : ℕ+) (a : PosAllVPV n),
      (∏ i : Fin n, (((h : ℕ) * a.1 i : ℕ) : ℂ) ^ (-s i)) =
        (h : ℂ) ^ (-(∑ i, s i)) * ∏ i, (a.1 i : ℂ) ^ (-s i) := by
    intro h a
    have hp1 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
    have hmul : ∀ i : Fin n, (((h : ℕ) * a.1 i : ℕ) : ℂ) ^ (-s i) =
        (h : ℂ) ^ (-s i) * (a.1 i : ℂ) ^ (-s i) := fun i ↦ by
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    simp_rw [hmul, Finset.prod_mul_distrib,
      prod_cpow_eq_cpow_sum Finset.univ hp1 (fun i ↦ -s i), Finset.sum_neg_distrib]
  have hprod_summ : Summable fun p : ℕ+ × PosAllVPV n ↦
      (p.1 : ℂ) ^ (-(∑ i, s i)) * ∏ i, (p.2.1 i : ℂ) ^ (-s i) := by
    refine ((posAllEquiv hn).summable_iff (f := fun b : PosAllCone n ↦
      ∏ i, (b.1 i : ℂ) ^ (-s i)).mpr hcone_summ).congr fun p ↦ ?_
    exact hsplit p.1 p.2
  have hfactor : (∑' b : PosAllCone n, ∏ i, (b.1 i : ℂ) ^ (-s i)) =
      riemannZeta (∑ i, s i) * ∑' a : PosAllVPV n, ∏ i, (a.1 i : ℂ) ^ (-s i) := by
    rw [← (posAllEquiv hn).tsum_eq]
    have heq : (∑' p : ℕ+ × PosAllVPV n, ∏ i, ((posAllEquiv hn p).1 i : ℂ) ^ (-s i)) =
        ∑' p : ℕ+ × PosAllVPV n,
          (p.1 : ℂ) ^ (-(∑ i, s i)) * ∏ i, (p.2.1 i : ℂ) ^ (-s i) :=
      tsum_congr fun p ↦ hsplit p.1 p.2
    rw [heq]
    have hprod_split : (∑' p : ℕ+ × PosAllVPV n,
        (p.1 : ℂ) ^ (-(∑ i, s i)) * ∏ i, (p.2.1 i : ℂ) ^ (-s i)) =
        ∑' h : ℕ+, ∑' a : PosAllVPV n,
          (h : ℂ) ^ (-(∑ i, s i)) * ∏ i, (a.1 i : ℂ) ^ (-s i) :=
      hprod_summ.tsum_prod' (fun b ↦ hprod_summ.prod_factor b)
    rw [hprod_split]
    have hsep : (∑' h : ℕ+, ∑' a : PosAllVPV n,
        (h : ℂ) ^ (-(∑ i, s i)) * ∏ i, (a.1 i : ℂ) ^ (-s i)) =
        (∑' h : ℕ+, (h : ℂ) ^ (-(∑ i, s i))) *
          ∑' a : PosAllVPV n, ∏ i, (a.1 i : ℂ) ^ (-s i) := by
      simp_rw [tsum_mul_left, tsum_mul_right]
    rw [hsep, tsum_pnat_cpow_neg hsum_re]
  exact eq_div_of_mul_eq hzeta_ne (by rw [mul_comm, ← hfactor, hcone_eval])

/-- Reciprocal-product formulation of `study8_zeta`. -/
theorem study8_zeta_one_div {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℂ} (hs : ∀ i, 1 < (s i).re) :
    (∑' a : PosAllVPV n, 1 / ∏ i, (a.1 i : ℂ) ^ s i) =
      (∏ i, riemannZeta (s i)) / riemannZeta (∑ i, s i) := by
  rw [← study8_zeta hn hs]
  refine tsum_congr fun a ↦ ?_
  simp [Complex.cpow_neg, Finset.prod_inv_distrib, one_div]

/-! ### Study 1: 2D upper-wedge and half-open geometric VPV sums -/

/-- **Study 1 (sharp upper-wedge VPV sum)**: for `‖z‖ < 1` and `‖y * z‖ < 1`, the sum over all
coprime pairs `(a, b)` with `0 ≤ a < b` of `y^a z^b / (1 - y^a z^b)` equals
`z / ((1 - z)(1 - y z))`. -/
theorem study1_upperWedge_sharp {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∑' p : UpperWedgeVPV, (y ^ p.1.1 * z ^ p.1.2) / (1 - y ^ p.1.1 * z ^ p.1.2)) =
      z / ((1 - z) * (1 - y * z)) := by
  have hnorm_pair : Summable fun p : ℕ × ℕ ↦ ‖z * ((y * z) ^ p.1 * z ^ p.2)‖ := by
    have h1 : Summable fun k : ℕ ↦ ‖(y * z) ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hyz
    have h2 : Summable fun k : ℕ ↦ ‖z ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hz
    have hmul : Summable fun p : ℕ × ℕ ↦ ‖(y * z) ^ p.1‖ * ‖z ^ p.2‖ :=
      h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine (hmul.mul_left ‖z‖).congr fun p ↦ ?_
    rw [norm_mul, norm_mul]
  have hcone_summ : Summable fun b : UpperWedgeCone ↦ y ^ b.1.1 * z ^ b.1.2 := by
    refine Summable.of_norm ?_
    have hnorm_back : Summable fun p : ℕ × ℕ ↦ ‖y ^ p.1 * z ^ (p.1 + 1 + p.2)‖ := by
      refine hnorm_pair.congr fun p ↦ ?_
      rw [pow_add, pow_add, pow_one, mul_pow]
      ring_nf
    have heq : (fun b : UpperWedgeCone ↦ ‖y ^ b.1.1 * z ^ b.1.2‖) =
        fun b : UpperWedgeCone ↦ ‖y ^ b.1.1 * z ^ (b.1.1 + 1 + (b.1.2 - b.1.1 - 1))‖ := by
      funext b
      have hb : b.1.1 < b.1.2 := b.2
      have hexp : b.1.1 + 1 + (b.1.2 - b.1.1 - 1) = b.1.2 := by omega
      rw [hexp]
    rw [heq]
    exact upperWedgeConeEquiv.symm.summable_iff.mpr hnorm_back
  have hcone_eval : (∑' b : UpperWedgeCone, y ^ b.1.1 * z ^ b.1.2) =
      z / ((1 - z) * (1 - y * z)) := by
    rw [← upperWedgeConeEquiv.tsum_eq]
    have hrewrite : (∑' p : ℕ × ℕ,
        y ^ (upperWedgeConeEquiv p).1.1 * z ^ (upperWedgeConeEquiv p).1.2) =
        ∑' p : ℕ × ℕ, z * ((y * z) ^ p.1 * z ^ p.2) := by
      refine tsum_congr fun p ↦ ?_
      change y ^ p.1 * z ^ (p.1 + 1 + p.2) = z * ((y * z) ^ p.1 * z ^ p.2)
      rw [pow_add, pow_add, pow_one, mul_pow]
      ring
    rw [hrewrite, tsum_mul_left]
    have h1 : Summable fun k : ℕ ↦ ‖(y * z) ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hyz
    have h2 : Summable fun k : ℕ ↦ ‖z ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hz
    rw [← tsum_mul_tsum_of_summable_norm h1 h2, tsum_geometric_of_norm_lt_one hyz,
      tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv, mul_inv]
    ring
  have hlt : ∀ p : UpperWedgeVPV, ‖y ^ p.1.1 * z ^ p.1.2‖ < 1 := by
    intro p
    have hp : p.1.1 < p.1.2 := p.2.1
    have hpow : p.1.2 = p.1.1 + 1 + (p.1.2 - p.1.1 - 1) := by omega
    conv_lhs => rw [hpow, pow_add, pow_add, pow_one]
    have hmul : y ^ p.1.1 * (z ^ p.1.1 * z * z ^ (p.1.2 - p.1.1 - 1)) =
        z * ((y * z) ^ p.1.1 * z ^ (p.1.2 - p.1.1 - 1)) := by
      rw [mul_pow]; ring
    rw [hmul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hle1 : ‖y * z‖ ^ p.1.1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hyz.le
    have hle2 : ‖z‖ ^ (p.1.2 - p.1.1 - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
    calc
      ‖z‖ * (‖y * z‖ ^ p.1.1 * ‖z‖ ^ (p.1.2 - p.1.1 - 1)) ≤ ‖z‖ * (1 * 1) := by gcongr
      _ = ‖z‖ := by ring
      _ < 1 := hz
  have hprod_summ : Summable fun p : UpperWedgeVPV × ℕ+ ↦
      (y ^ p.1.1.1 * z ^ p.1.1.2) ^ (p.2 : ℕ) := by
    refine (upperWedgeEquiv.summable_iff.mpr hcone_summ).congr fun p ↦ ?_
    simp [upperWedgeEquiv, mul_pow, pow_mul, mul_comm (p.2 : ℕ)]
  rw [← hcone_eval, ← upperWedgeEquiv.tsum_eq]
  have heq : (∑' p : UpperWedgeVPV × ℕ+,
      y ^ (upperWedgeEquiv p).1.1 * z ^ (upperWedgeEquiv p).1.2) =
      ∑' p : UpperWedgeVPV × ℕ+, (y ^ p.1.1.1 * z ^ p.1.1.2) ^ (p.2 : ℕ) := by
    refine tsum_congr fun p ↦ ?_
    simp [upperWedgeEquiv, mul_pow, pow_mul, mul_comm (p.2 : ℕ)]
  rw [heq]
  have hprod_split : (∑' p : UpperWedgeVPV × ℕ+, (y ^ p.1.1.1 * z ^ p.1.1.2) ^ (p.2 : ℕ)) =
      ∑' p : UpperWedgeVPV, ∑' h : ℕ+, (y ^ p.1.1 * z ^ p.1.2) ^ (h : ℕ) :=
    hprod_summ.tsum_prod' (fun b ↦ hprod_summ.prod_factor b)
  rw [hprod_split]
  refine tsum_congr fun p ↦ ?_
  exact (hasSum_pnat_pow (hlt p)).tsum_eq.symm

/-- **Study 1 (`‖y‖ < 1, ‖z‖ < 1`)**: 2D upper-wedge geometric VPV identity. -/
theorem study1_upperWedge {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∑' p : UpperWedgeVPV, (y ^ p.1.1 * z ^ p.1.2) / (1 - y ^ p.1.1 * z ^ p.1.2)) =
      z / ((1 - z) * (1 - y * z)) :=
  study1_upperWedge_sharp hz (by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hy.le) hz)

/-- Equiv identifying 2D half-open coprime pairs with `PosHalfOpenVPV 1`. -/
def posHalfOpenPairEquiv : PosHalfOpenPairVPV ≃ PosHalfOpenVPV 1 where
  toFun p := ⟨![p.1.1, p.1.2], ⟨by rw [finset_gcd_vec2]; exact p.2.2, p.2.1⟩⟩
  invFun a := ⟨(a.1 0, a.1 1), ⟨a.2.2, by
    have hg := a.2.1
    rw [show a.1 = ![a.1 0, a.1 1] from List.ofFn_inj.mp rfl, finset_gcd_vec2] at hg
    exact hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

/-- **Study 1 (unrestricted half-open 2D quadrant)**: for `‖y‖ < 1, ‖z‖ < 1`, summing over all
coprime pairs `(a, b)` with `a ≥ 0, b ≥ 1` gives `z / ((1 - y)(1 - z))`. -/
theorem study1_posHalfOpen2D {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∑' p : PosHalfOpenPairVPV, (y ^ p.1.1 * z ^ p.1.2) / (1 - y ^ p.1.1 * z ^ p.1.2)) =
      z / ((1 - y) * (1 - z)) := by
  have h8 := study8_geom (n := 1) (q := ![y, z]) (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosHalfOpenPairVPV, (y ^ p.1.1 * z ^ p.1.2) / (1 - y ^ p.1.1 * z ^ p.1.2)) =
      ∑' a : PosHalfOpenVPV 1,
        (∏ i, ![y, z] i ^ (a.1 i)) / (1 - ∏ i, ![y, z] i ^ (a.1 i)) := by
    rw [← posHalfOpenPairEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [posHalfOpenPairEquiv, Fin.prod_univ_two]
  rw [heq, h8]
  simp [Fin.prod_univ_two]

/-! ### Study 2: 2D strictly positive Dirichlet VPV identity -/

/-- Equiv identifying `PosPairVPV` with `PosAllVPV 2`. -/
def posPairEquiv : PosPairVPV ≃ PosAllVPV 2 where
  toFun p := ⟨![p.1.1, p.1.2], by
    refine ⟨fun i ↦ by fin_cases i <;> [exact p.2.1; exact p.2.2.1], ?_⟩
    rw [finset_gcd_vec2]
    exact p.2.2.2⟩
  invFun a := ⟨(a.1 0, a.1 1), by
    refine ⟨a.2.1 0, a.2.1 1, ?_⟩
    have hg := a.2.2
    rw [show a.1 = ![a.1 0, a.1 1] from List.ofFn_inj.mp rfl, finset_gcd_vec2] at hg
    exact hg⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

/-- Summability of the 2D coprime Dirichlet series on `PosPairVPV`. -/
theorem summable_posPairVPV_cpow {y z : ℂ} (hy : 1 < y.re) (hz : 1 < z.re) :
    Summable fun p : PosPairVPV ↦ 1 / ((p.1.1 : ℂ) ^ y * (p.1.2 : ℂ) ^ z) := by
  have h8 := summable_posAllVPV_cpow (n := 2) (s := ![y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  refine (posPairEquiv.summable_iff.mpr h8).congr fun p ↦ ?_
  simp [posPairEquiv, Fin.prod_univ_two, Complex.cpow_neg, one_div]

/-- **Study 2 (2D Dirichlet VPV identity)**: for `1 < Re y` and `1 < Re z`,
`∑_{gcd(a,b)=1, a,b≥1} 1 / (a^y b^z) = ζ(y) ζ(z) / ζ(y + z)`. -/
theorem study2_posPairVPV {y z : ℂ} (hy : 1 < y.re) (hz : 1 < z.re) :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ y * (p.1.2 : ℂ) ^ z)) =
      riemannZeta y * riemannZeta z / riemannZeta (y + z) := by
  have h8 := study8_zeta_one_div (n := 2) (by decide) (s := ![y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ y * (p.1.2 : ℂ) ^ z)) =
      ∑' a : PosAllVPV 2, 1 / ∏ i, (a.1 i : ℂ) ^ (![y, z] i) := by
    rw [← posPairEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [posPairEquiv, Fin.prod_univ_two]
  rw [heq, h8]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

private def posPairPartitionEquiv :
    StrictUpperPairVPV ⊕ StrictUpperPairVPV ⊕ Unit ≃ PosPairVPV where
  toFun
    | .inl p => ⟨p.1, p.2.1, Nat.one_le_of_lt (lt_of_le_of_lt p.2.1 p.2.2.1), p.2.2.2⟩
    | .inr (.inl p) => ⟨(p.1.2, p.1.1),
        Nat.one_le_of_lt (lt_of_le_of_lt p.2.1 p.2.2.1), p.2.1, p.2.2.2.symm⟩
    | .inr (.inr ()) => ⟨(1, 1), le_rfl, le_rfl, Nat.coprime_one_left 1⟩
  invFun p :=
    if h1 : p.1.1 < p.1.2 then
      .inl ⟨p.1, p.2.1, h1, p.2.2.2⟩
    else if h2 : p.1.2 < p.1.1 then
      .inr (.inl ⟨(p.1.2, p.1.1), p.2.2.1, h2, p.2.2.2.symm⟩)
    else
      .inr (.inr ())
  left_inv x := by
    rcases x with p | (p | ⟨⟩)
    · simp [p.2.2.1]
    · have h1 : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.2.1.le
      simp [h1, p.2.2.1]
    · simp
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ha, hb, hcop⟩
    by_cases h1 : a < b
    · simp [h1]
    · by_cases h2 : b < a
      · simp [h1, h2]
      · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hab
        have hgcd : Nat.gcd a a = 1 := hcop
        rw [Nat.gcd_self] at hgcd
        subst hgcd
        simp

/-- Reflection identity splitting `PosPairVPV` into `1 ≤ a < b`, `(1, 1)`, and `1 ≤ b < a`. -/
theorem study2_strictUpperPair_relation {y z : ℂ} (hy : 1 < y.re) (hz : 1 < z.re) :
    (∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ y * (p.1.2 : ℂ) ^ z)) +
      (∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ z * (p.1.2 : ℂ) ^ y)) + 1 =
      riemannZeta y * riemannZeta z / riemannZeta (y + z) := by
  let f : PosPairVPV → ℂ := fun q ↦ 1 / ((q.1.1 : ℂ) ^ y * (q.1.2 : ℂ) ^ z)
  let g1 : StrictUpperPairVPV ⊕ StrictUpperPairVPV ⊕ Unit → ℂ :=
    fun x ↦ f (posPairPartitionEquiv x)
  let g2 : StrictUpperPairVPV ⊕ Unit → ℂ := fun x ↦ g1 (.inr x)
  have hs : Summable g1 :=
    (posPairPartitionEquiv.summable_iff (f := f)).mpr (summable_posPairVPV_cpow hy hz)
  have h1 : Summable fun p : StrictUpperPairVPV ↦ g1 (.inl p) :=
    hs.comp_injective Sum.inl_injective
  have h23 : Summable g2 := hs.comp_injective Sum.inr_injective
  have h2 : Summable fun p : StrictUpperPairVPV ↦ g2 (.inl p) :=
    h23.comp_injective Sum.inl_injective
  have h3 : Summable fun u : Unit ↦ g2 (.inr u) :=
    h23.comp_injective Sum.inr_injective
  have hsum123 : (∑' x, g1 x) = (∑' p, g1 (.inl p)) + ∑' x, g2 x :=
    Summable.tsum_sum (f := g1) h1 h23
  have hsum23 : (∑' x, g2 x) = (∑' p, g2 (.inl p)) + ∑' u, g2 (.inr u) :=
    Summable.tsum_sum (f := g2) h2 h3
  have hpair := study2_posPairVPV hy hz
  rw [← posPairPartitionEquiv.tsum_eq (f := f)] at hpair
  change (∑' x, g1 x) = _ at hpair
  rw [hsum123, hsum23] at hpair
  have hterm1 : (∑' p : StrictUpperPairVPV, g1 (.inl p)) =
      ∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ y * (p.1.2 : ℂ) ^ z) := rfl
  have hterm2 : (∑' p : StrictUpperPairVPV, g2 (.inl p)) =
      ∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ z * (p.1.2 : ℂ) ^ y) := by
    refine tsum_congr fun p ↦ ?_
    change 1 / ((p.1.2 : ℂ) ^ y * (p.1.1 : ℂ) ^ z) = _
    rw [mul_comm]
  have hterm3 : (∑' u : Unit, g2 (.inr u)) = 1 := by
    have hval : ∀ u : Unit, g2 (.inr u) = 1 := fun _ ↦ by
      simp [g2, g1, f, posPairPartitionEquiv]
    simp_rw [hval]
    simp
  rw [hterm1, hterm2, hterm3] at hpair
  linear_combination hpair

/-- Diagonal `y = z = s` evaluation of the strictly upper coprime 2D Dirichlet sum. -/
theorem study2_strictUpperPair_diag {s : ℂ} (hs : 1 < s.re) :
    (∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ s * (p.1.2 : ℂ) ^ s)) =
      (riemannZeta s ^ 2 / riemannZeta (2 * s) - 1) / 2 := by
  have hrel := study2_strictUpperPair_relation hs hs
  rw [two_mul, sq]
  linear_combination hrel / 2

/-! ### Study 3: Specializations of the 2D geometric VPV sum -/

private lemma norm_nat_cpow_neg_lt_one {m : ℕ} (hm : 1 < m) {s : ℂ} (hs : 0 < s.re) :
    ‖(m : ℂ) ^ (-s)‖ < 1 := by
  have hm_pos : 0 < m := lt_trans Nat.zero_lt_one hm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  rw [Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hm1 (neg_neg_of_pos hs)

private lemma natCast_cpow_natPow_mul (m a : ℕ) (z : ℂ) :
    ((m : ℂ) ^ z) ^ a = (m : ℂ) ^ ((a : ℂ) * z) := by
  rw [← Complex.cpow_nat_mul, Nat.cast_comm]

private lemma natCast_cpow_pow_comm (m a : ℕ) (z : ℂ) :
    ((m : ℂ) ^ z) ^ a = ((m ^ a : ℕ) : ℂ) ^ z := by
  rw [natCast_cpow_natPow_mul, Complex.natCast_cpow_natCast_mul, Nat.cast_pow]

private lemma nat_cpow_neg_pow_mul {a b : ℕ} {s : ℂ} :
    ((3 : ℂ) ^ (-s)) ^ a * ((2 : ℂ) ^ (-s)) ^ b /
        (1 - ((3 : ℂ) ^ (-s)) ^ a * ((2 : ℂ) ^ (-s)) ^ b) =
      1 / ((3 : ℂ) ^ ((a : ℂ) * s) * (2 : ℂ) ^ ((b : ℂ) * s) - 1) := by
  have h3 : ((3 : ℂ) ^ (-s)) ^ a = (3 : ℂ) ^ (-((a : ℂ) * s)) := by
    simpa [mul_neg] using natCast_cpow_natPow_mul 3 a (-s)
  have h2 : ((2 : ℂ) ^ (-s)) ^ b = (2 : ℂ) ^ (-((b : ℂ) * s)) := by
    simpa [mul_neg] using natCast_cpow_natPow_mul 2 b (-s)
  rw [h3, h2, Complex.cpow_neg, Complex.cpow_neg]
  have hne3 : (3 : ℂ) ^ ((a : ℂ) * s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ by norm_num at h
  have hne2 : (2 : ℂ) ^ ((b : ℂ) * s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ by norm_num at h
  field_simp

/-- **Study 3 (first identity, unrestricted half-open 2D quadrant)**: for `0 < Re s`, setting
`(y, z) = (3^{-s}, 2^{-s})` in `study1_posHalfOpen2D` gives
`2^{-s} / ((1 - 3^{-s})(1 - 2^{-s}))`. -/
theorem study3_pow3_pow2_posHalfOpen {s : ℂ} (hs : 0 < s.re) :
    (∑' p : PosHalfOpenPairVPV,
        1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * s) * (2 : ℂ) ^ ((p.1.2 : ℂ) * s) - 1)) =
      (2 : ℂ) ^ (-s) / ((1 - (3 : ℂ) ^ (-s)) * (1 - (2 : ℂ) ^ (-s))) := by
  have h3 : ‖(3 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have h2 : ‖(2 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  rw [← study1_posHalfOpen2D h3 h2]
  refine tsum_congr fun p ↦ nat_cpow_neg_pow_mul.symm

/-- Series expansion of `study3_pow3_pow2_posHalfOpen` into `(3^m 2^n)^{-s}`. -/
theorem study3_pow3_pow2_posHalfOpen_expand {s : ℂ} (hs : 0 < s.re) :
    (∑' p : PosHalfOpenPairVPV,
        1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * s) * (2 : ℂ) ^ ((p.1.2 : ℂ) * s) - 1)) =
      (2 : ℂ) ^ (-s) * ∑' p : ℕ × ℕ, ((3 ^ p.1 * 2 ^ p.2 : ℕ) : ℂ) ^ (-s) := by
  rw [study3_pow3_pow2_posHalfOpen hs]
  have h3 : ‖(3 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have h2 : ‖(2 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have hs3 : Summable fun m : ℕ ↦ ‖((3 : ℂ) ^ (-s)) ^ m‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h3
  have hs2 : Summable fun n : ℕ ↦ ‖((2 : ℂ) ^ (-s)) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h2
  have hprod : (1 - (3 : ℂ) ^ (-s))⁻¹ * (1 - (2 : ℂ) ^ (-s))⁻¹ =
      ∑' p : ℕ × ℕ, ((3 ^ p.1 * 2 ^ p.2 : ℕ) : ℂ) ^ (-s) := by
    rw [← tsum_geometric_of_norm_lt_one h3, ← tsum_geometric_of_norm_lt_one h2,
      tsum_mul_tsum_of_summable_norm hs3 hs2]
    refine tsum_congr fun p ↦ ?_
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      natCast_cpow_pow_comm 3 p.1 (-s), natCast_cpow_pow_comm 2 p.2 (-s),
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [← hprod, div_eq_mul_inv, mul_inv]

/-- **Study 3 (first identity, upper wedge `0 ≤ a < b`)**: for `0 < Re s`, setting
`(y, z) = (3^{-s}, 2^{-s})` in `study1_upperWedge` yields `2^{-s} / ((1 - 2^{-s})(1 - 6^{-s}))`. -/
theorem study3_pow3_pow2_upperWedge {s : ℂ} (hs : 0 < s.re) :
    (∑' p : UpperWedgeVPV,
        1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * s) * (2 : ℂ) ^ ((p.1.2 : ℂ) * s) - 1)) =
      (2 : ℂ) ^ (-s) / ((1 - (2 : ℂ) ^ (-s)) * (1 - (6 : ℂ) ^ (-s))) := by
  have h3 : ‖(3 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have h2 : ‖(2 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have h6 : (3 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) = (6 : ℂ) ^ (-s) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      ← Complex.natCast_mul_natCast_cpow 3 2 (-s)]
    norm_num
  rw [← h6, ← study1_upperWedge h3 h2]
  refine tsum_congr fun p ↦ nat_cpow_neg_pow_mul.symm

/-- Series expansion of `study3_pow3_pow2_upperWedge` into `2^{-s} ∑ (6^m 2^n)^{-s}`. -/
theorem study3_pow3_pow2_upperWedge_expand {s : ℂ} (hs : 0 < s.re) :
    (∑' p : UpperWedgeVPV,
        1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * s) * (2 : ℂ) ^ ((p.1.2 : ℂ) * s) - 1)) =
      (2 : ℂ) ^ (-s) * ∑' p : ℕ × ℕ, ((6 ^ p.1 * 2 ^ p.2 : ℕ) : ℂ) ^ (-s) := by
  rw [study3_pow3_pow2_upperWedge hs]
  have h6 : ‖(6 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have h2 : ‖(2 : ℂ) ^ (-s)‖ < 1 := norm_nat_cpow_neg_lt_one (by decide) hs
  have hs6 : Summable fun m : ℕ ↦ ‖((6 : ℂ) ^ (-s)) ^ m‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h6
  have hs2 : Summable fun n : ℕ ↦ ‖((2 : ℂ) ^ (-s)) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h2
  have hprod : (1 - (2 : ℂ) ^ (-s))⁻¹ * (1 - (6 : ℂ) ^ (-s))⁻¹ =
      ∑' p : ℕ × ℕ, ((6 ^ p.1 * 2 ^ p.2 : ℕ) : ℂ) ^ (-s) := by
    rw [mul_comm, ← tsum_geometric_of_norm_lt_one h6, ← tsum_geometric_of_norm_lt_one h2,
      tsum_mul_tsum_of_summable_norm hs6 hs2]
    refine tsum_congr fun p ↦ ?_
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      natCast_cpow_pow_comm 6 p.1 (-s), natCast_cpow_pow_comm 2 p.2 (-s),
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [← hprod, div_eq_mul_inv, mul_inv]

/-- **Study 3 (diagonal `y = z`)**: for `‖z‖ < 1`,
`∑_{gcd(a,b)=1, 0 ≤ a < b} z^{a+b} / (1 - z^{a+b}) = z / ((1 - z)(1 - z^2))`. -/
theorem study3_diagonal_z {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' p : UpperWedgeVPV, z ^ (p.1.1 + p.1.2) / (1 - z ^ (p.1.1 + p.1.2))) =
      z / ((1 - z) * (1 - z ^ 2)) := by
  simpa [pow_add, sq] using study1_upperWedge hz hz

/-- **Study 3 (constant-weight `y = 1`)**: for `‖z‖ < 1`,
`∑_{gcd(a,b)=1, 0 ≤ a < b} z^b / (1 - z^b) = z / (1 - z)^2`. -/
theorem study3_y_one {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' p : UpperWedgeVPV, z ^ p.1.2 / (1 - z ^ p.1.2)) = z / (1 - z) ^ 2 := by
  have h1 : ‖(1 : ℂ) * z‖ < 1 := by simpa using hz
  simpa [one_pow, one_mul, sq] using study1_upperWedge_sharp hz h1

private lemma norm_ofReal_sin_sq_lt_one {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    ‖((Real.sin θ ^ 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [h1]
  linarith [sq_pos_of_ne_zero hcos]

/-- Real diagonal specialization at `z = sin^2 θ` (`cos θ ≠ 0`). -/
theorem study3_sin_sq_diag {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (∑' p : UpperWedgeVPV,
        (Real.sin θ ^ 2) ^ (p.1.1 + p.1.2) / (1 - (Real.sin θ ^ 2) ^ (p.1.1 + p.1.2))) =
      Real.tan θ ^ 2 / (1 - Real.sin θ ^ 4) := by
  have hz := norm_ofReal_sin_sq_lt_one hcos
  have hc := study3_diagonal_z hz
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_tan, Complex.ofReal_sin] at hc ⊢
  rw [hc, Complex.tan_eq_sin_div_cos]
  have h1 : (1 : ℂ) - (Complex.sin (θ : ℂ)) ^ 2 = (Complex.cos (θ : ℂ)) ^ 2 := by
    simpa [Complex.ofReal_sin, Complex.ofReal_cos] using
      congrArg (fun x : ℝ ↦ (x : ℂ)) (show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ])
  have hcos_c : Complex.cos (θ : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_cos] using Complex.ofReal_ne_zero.mpr hcos
  rw [h1]
  field_simp [hcos_c]

/-- Real `y = 1` specialization at `z = sin^2 θ` (`cos θ ≠ 0`). -/
theorem study3_sin_sq_y_one {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (∑' p : UpperWedgeVPV,
        (Real.sin θ ^ 2) ^ p.1.2 / (1 - (Real.sin θ ^ 2) ^ p.1.2)) =
      Real.tan θ ^ 2 / Real.cos θ ^ 2 := by
  have hz := norm_ofReal_sin_sq_lt_one hcos
  have hc := study3_y_one hz
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_tan, Complex.ofReal_sin, Complex.ofReal_cos] at hc ⊢
  rw [hc, Complex.tan_eq_sin_div_cos]
  have h1 : (1 : ℂ) - (Complex.sin (θ : ℂ)) ^ 2 = (Complex.cos (θ : ℂ)) ^ 2 := by
    simpa [Complex.ofReal_sin, Complex.ofReal_cos] using
      congrArg (fun x : ℝ ↦ (x : ℂ)) (show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ])
  have hcos_c : Complex.cos (θ : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_cos] using Complex.ofReal_ne_zero.mpr hcos
  rw [h1]
  field_simp [hcos_c]

/-- Underlying geometric series `∑_{n ≥ 0} sin^{2n}(θ) = 1 / cos^2(θ)` (`cos θ ≠ 0`). -/
theorem study3_sin_sq_geom {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (∑' n : ℕ, (Real.sin θ ^ 2) ^ n) = 1 / Real.cos θ ^ 2 := by
  have h1 : Real.sin θ ^ 2 < 1 := by
    have : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    linarith [sq_pos_of_ne_zero hcos]
  rw [tsum_geometric_of_lt_one (sq_nonneg _) h1, one_div]
  congr 1
  linarith [Real.sin_sq_add_cos_sq θ]

/-- Real diagonal specialization at `z = tan^2 θ` (`tan^2 θ < 1`). -/
theorem study3_tan_sq_diag {θ : ℝ} (htan : Real.tan θ ^ 2 < 1) :
    (∑' p : UpperWedgeVPV,
        (Real.tan θ ^ 2) ^ (p.1.1 + p.1.2) / (1 - (Real.tan θ ^ 2) ^ (p.1.1 + p.1.2))) =
      Real.tan θ ^ 2 / ((1 - Real.tan θ ^ 2) * (1 - Real.tan θ ^ 4)) := by
  have hz : ‖((Real.tan θ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hc := study3_diagonal_z hz
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_tan] at hc ⊢
  rw [hc]
  ring_nf

/-- Real `y = 1` specialization at `z = tan^2 θ` (`tan^2 θ < 1`). -/
theorem study3_tan_sq_y_one {θ : ℝ} (htan : Real.tan θ ^ 2 < 1) :
    (∑' p : UpperWedgeVPV,
        (Real.tan θ ^ 2) ^ p.1.2 / (1 - (Real.tan θ ^ 2) ^ p.1.2)) =
      Real.tan θ ^ 2 / (1 - Real.tan θ ^ 2) ^ 2 := by
  have hz : ‖((Real.tan θ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hc := study3_y_one hz
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_tan] at hc ⊢
  exact hc

/-! ### Study 4: Exact evaluations of 2D coprime Dirichlet sums -/

private lemma bernoulli'_five_val : bernoulli' 5 = 0 := by
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide : 5 ≠ 1)]
  exact bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli'_six_val : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_five_val]

private lemma bernoulli'_seven_val : bernoulli' 7 = 0 := by
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide : 7 ≠ 1)]
  exact bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_eight_val : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 8 ≠ 1), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_five_val, bernoulli'_six_val,
    bernoulli'_seven_val]

/-- Exact value `ζ(8) = π^8 / 9450`. -/
theorem riemannZeta_eight : riemannZeta 8 = (Real.pi : ℂ) ^ 8 / 9450 := by
  have h := riemannZeta_two_mul_nat (k := 4) (by decide)
  rw [show (2 * 4 : ℕ) = 8 by decide] at h
  norm_num [Nat.factorial] at h
  rw [h, bernoulli_eight_val]
  push_cast
  ring

private lemma riemannZeta_ofReal_eq_re {r : ℝ} (hr : 1 < r) :
    riemannZeta (r : ℂ) = ((riemannZeta (r : ℂ)).re : ℂ) := by
  have hr_re : 1 < (r : ℂ).re := by simpa using hr
  rw [zeta_eq_tsum_one_div_nat_cpow hr_re]
  have hts : (∑' n : ℕ, 1 / (n : ℂ) ^ (r : ℂ)) = ((∑' n : ℕ, 1 / (n : ℝ) ^ r : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [hts, Complex.ofReal_re]

/-- **Study 4 (complex `(2, 2)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^2 b^2) = 5 / 2`. -/
theorem study4_eval_2_2_complex :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℕ) * (p.1.2 : ℂ) ^ (2 : ℕ))) = 5 / 2 := by
  have h2 := study2_posPairVPV (y := 2) (z := 2) (by norm_num) (by norm_num)
  have heq : (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℕ) * (p.1.2 : ℂ) ^ (2 : ℕ))) =
      ∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℂ) * (p.1.2 : ℂ) ^ (2 : ℂ)) := by
    refine tsum_congr fun p ↦ ?_
    simp
  rw [heq, h2, show (2 + 2 : ℂ) = 4 by norm_num, riemannZeta_two, riemannZeta_four]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- **Study 4 (real `(2, 2)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^2 b^2) = 5 / 2`. -/
theorem study4_eval_2_2 :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2)) = 5 / 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  convert study4_eval_2_2_complex using 1
  · refine tsum_congr fun p ↦ ?_
    push_cast
    rfl
  · norm_num

/-- **Study 4 (complex `(2, 3)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^2 b^3) = π^2 ζ(3) / (6 ζ(5))`. -/
theorem study4_eval_2_3_complex :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℕ) * (p.1.2 : ℂ) ^ (3 : ℕ))) =
      (Real.pi : ℂ) ^ 2 * riemannZeta 3 / (6 * riemannZeta 5) := by
  have h2 := study2_posPairVPV (y := 2) (z := 3) (by norm_num) (by norm_num)
  have heq : (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℕ) * (p.1.2 : ℂ) ^ (3 : ℕ))) =
      ∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℂ) * (p.1.2 : ℂ) ^ (3 : ℂ)) := by
    refine tsum_congr fun p ↦ ?_
    simp
  rw [heq, h2, show (2 + 3 : ℂ) = 5 by norm_num, riemannZeta_two]
  ring

/-- **Study 4 (real `(2, 3)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^2 b^3) = π^2 ζ(3) / (6 ζ(5))`. -/
theorem study4_eval_2_3 :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 3)) =
      Real.pi ^ 2 * (riemannZeta 3).re / (6 * (riemannZeta 5).re) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  have hc := study4_eval_2_3_complex
  have h3 := riemannZeta_ofReal_eq_re (r := 3) (by norm_num)
  have h5 := riemannZeta_ofReal_eq_re (r := 5) (by norm_num)
  norm_num at h3 h5
  rw [h3, h5] at hc
  calc
    (∑' p : PosPairVPV, ((1 / ((p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 3) : ℝ) : ℂ))
        = ∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℕ) * (p.1.2 : ℂ) ^ (3 : ℕ)) := by
          refine tsum_congr fun p ↦ ?_
          push_cast; rfl
    _ = ((Real.pi ^ 2 * (riemannZeta 3).re / (6 * (riemannZeta 5).re) : ℝ) : ℂ) := by
          rw [hc]; push_cast; rfl

/-- **Study 4 (complex `(3, 5)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^3 b^5) = 9450 ζ(3) ζ(5) / π^8`. -/
theorem study4_eval_3_5_complex :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (3 : ℕ) * (p.1.2 : ℂ) ^ (5 : ℕ))) =
      9450 * riemannZeta 3 * riemannZeta 5 / (Real.pi : ℂ) ^ 8 := by
  have h2 := study2_posPairVPV (y := 3) (z := 5) (by norm_num) (by norm_num)
  have heq : (∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (3 : ℕ) * (p.1.2 : ℂ) ^ (5 : ℕ))) =
      ∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (3 : ℂ) * (p.1.2 : ℂ) ^ (5 : ℂ)) := by
    refine tsum_congr fun p ↦ ?_
    simp
  rw [heq, h2, show (3 + 5 : ℂ) = 8 by norm_num, riemannZeta_eight]
  ring

/-- **Study 4 (real `(3, 5)` evaluation)**:
`∑_{gcd(a,b)=1, a,b ≥ 1} 1 / (a^3 b^5) = 9450 ζ(3) ζ(5) / π^8`. -/
theorem study4_eval_3_5 :
    (∑' p : PosPairVPV, 1 / ((p.1.1 : ℝ) ^ 3 * (p.1.2 : ℝ) ^ 5)) =
      9450 * (riemannZeta 3).re * (riemannZeta 5).re / Real.pi ^ 8 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  have hc := study4_eval_3_5_complex
  have h3 := riemannZeta_ofReal_eq_re (r := 3) (by norm_num)
  have h5 := riemannZeta_ofReal_eq_re (r := 5) (by norm_num)
  norm_num at h3 h5
  rw [h3, h5] at hc
  calc
    (∑' p : PosPairVPV, ((1 / ((p.1.1 : ℝ) ^ 3 * (p.1.2 : ℝ) ^ 5) : ℝ) : ℂ))
        = ∑' p : PosPairVPV, 1 / ((p.1.1 : ℂ) ^ (3 : ℕ) * (p.1.2 : ℂ) ^ (5 : ℕ)) := by
          refine tsum_congr fun p ↦ ?_
          push_cast; rfl
    _ = ((9450 * (riemannZeta 3).re * (riemannZeta 5).re / Real.pi ^ 8 : ℝ) : ℂ) := by
          rw [hc]; push_cast; rfl

/-! ### Studies 5, 6, 7: Explicit 3D, 4D, and 5D hyperquadrant VPV sums -/

private def tripleHalfOpenEquiv : PosTripleHalfOpenVPV ≃ PosHalfOpenVPV 2 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2], ⟨p.2.2, p.2.1⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2), ⟨a.2.2, by
    have hg := a.2.1
    rwa [show a.1 = ![a.1 0, a.1 1, a.1 2] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

private def triplePosEquiv : PosTripleVPV ≃ PosAllVPV 3 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2],
    ⟨fun i ↦ by fin_cases i <;> [exact p.2.1; exact p.2.2.1; exact p.2.2.2.1], p.2.2.2.2⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2), ⟨a.2.1 0, a.2.1 1, a.2.1 2, by
    have hg := a.2.2
    rwa [show a.1 = ![a.1 0, a.1 1, a.1 2] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

private def quadHalfOpenEquiv : PosQuadHalfOpenVPV ≃ PosHalfOpenVPV 3 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2], ⟨p.2.2, p.2.1⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2, a.1 3), ⟨a.2.2, by
    have hg := a.2.1
    rwa [show a.1 = ![a.1 0, a.1 1, a.1 2, a.1 3] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

private def quadPosEquiv : PosQuadVPV ≃ PosAllVPV 4 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2],
    ⟨fun i ↦ by fin_cases i <;>
      [exact p.2.1; exact p.2.2.1; exact p.2.2.2.1; exact p.2.2.2.2.1], p.2.2.2.2.2⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2, a.1 3), ⟨a.2.1 0, a.2.1 1, a.2.1 2, a.2.1 3, by
    have hg := a.2.2
    rwa [show a.1 = ![a.1 0, a.1 1, a.1 2, a.1 3] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

private def quintHalfOpenEquiv : PosQuintHalfOpenVPV ≃ PosHalfOpenVPV 4 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2], ⟨p.2.2, p.2.1⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2, a.1 3, a.1 4), ⟨a.2.2, by
    have hg := a.2.1
    rwa [show a.1 = ![a.1 0, a.1 1, a.1 2, a.1 3, a.1 4] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

private def quintPosEquiv : PosQuintVPV ≃ PosAllVPV 5 where
  toFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2],
    ⟨fun i ↦ by fin_cases i <;>
      [exact p.2.1; exact p.2.2.1; exact p.2.2.2.1; exact p.2.2.2.2.1; exact p.2.2.2.2.2.1],
      p.2.2.2.2.2.2⟩⟩
  invFun a := ⟨(a.1 0, a.1 1, a.1 2, a.1 3, a.1 4),
    ⟨a.2.1 0, a.2.1 1, a.2.1 2, a.2.1 3, a.2.1 4, by
      have hg := a.2.2
      rwa [show a.1 = ![a.1 0, a.1 1, a.1 2, a.1 3, a.1 4] from List.ofFn_inj.mp rfl] at hg⟩⟩
  left_inv p := by ext <;> rfl
  right_inv a := by
    ext1
    ext i
    fin_cases i <;> rfl

/-- **Study 5 (3D geometric hyperquadrant sum)**: for `‖x‖, ‖y‖, ‖z‖ < 1`,
`∑_{gcd(a,b,c)=1, a,b ≥ 0, c ≥ 1} (x^a y^b z^c) / (1 - x^a y^b z^c) = z / ((1-x)(1-y)(1-z))`. -/
theorem study5_geom {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∑' p : PosTripleHalfOpenVPV,
        (x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2) /
          (1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)) =
      z / ((1 - x) * (1 - y) * (1 - z)) := by
  have h8 := study8_geom (n := 2) (q := ![x, y, z]) (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosTripleHalfOpenVPV,
      (x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2) /
        (1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)) =
      ∑' a : PosHalfOpenVPV 2,
        (∏ i, ![x, y, z] i ^ (a.1 i)) / (1 - ∏ i, ![x, y, z] i ^ (a.1 i)) := by
    rw [← tripleHalfOpenEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [tripleHalfOpenEquiv, Fin.prod_univ_three, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_three, mul_assoc]

/-- **Study 5 (3D Dirichlet hyperquadrant sum)**: for `1 < Re x, Re y, Re z`,
`∑_{gcd(a,b,c)=1, a,b,c ≥ 1} 1 / (a^x b^y c^z) = ζ(x) ζ(y) ζ(z) / ζ(x + y + z)`. -/
theorem study5_zeta {x y z : ℂ} (hx : 1 < x.re) (hy : 1 < y.re) (hz : 1 < z.re) :
    (∑' p : PosTripleVPV, 1 / ((p.1.1 : ℂ) ^ x * (p.1.2.1 : ℂ) ^ y * (p.1.2.2 : ℂ) ^ z)) =
      riemannZeta x * riemannZeta y * riemannZeta z / riemannZeta (x + y + z) := by
  have h8 := study8_zeta_one_div (n := 3) (by decide) (s := ![x, y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosTripleVPV,
      1 / ((p.1.1 : ℂ) ^ x * (p.1.2.1 : ℂ) ^ y * (p.1.2.2 : ℂ) ^ z)) =
      ∑' a : PosAllVPV 3, 1 / ∏ i, (a.1 i : ℂ) ^ (![x, y, z] i) := by
    rw [← triplePosEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [triplePosEquiv, Fin.prod_univ_three, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_three, Fin.sum_univ_three, mul_assoc, add_assoc]

/-- **Study 6 (4D geometric hyperquadrant sum)**: for `‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`,
`∑_{gcd(a,b,c,d)=1, a,b,c ≥ 0, d ≥ 1} (w^a x^b y^c z^d) / (1 - w^a x^b y^c z^d) =`
`z / ((1-w)(1-x)(1-y)(1-z))`. -/
theorem study6_geom {w x y z : ℂ} (hw : ‖w‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∑' p : PosQuadHalfOpenVPV,
        (w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2) /
          (1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)) =
      z / ((1 - w) * (1 - x) * (1 - y) * (1 - z)) := by
  have h8 := study8_geom (n := 3) (q := ![w, x, y, z]) (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosQuadHalfOpenVPV,
      (w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2) /
        (1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)) =
      ∑' a : PosHalfOpenVPV 3,
        (∏ i, ![w, x, y, z] i ^ (a.1 i)) / (1 - ∏ i, ![w, x, y, z] i ^ (a.1 i)) := by
    rw [← quadHalfOpenEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [quadHalfOpenEquiv, Fin.prod_univ_four, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_four, mul_assoc]

/-- **Study 6 (4D Dirichlet hyperquadrant sum)**: for `1 < Re w, Re x, Re y, Re z`,
`∑_{gcd(a,b,c,d)=1, a,b,c,d ≥ 1} 1 / (a^w b^x c^y d^z) = ζ(w) ζ(x) ζ(y) ζ(z) / ζ(w + x + y + z)`.
-/
theorem study6_zeta {w x y z : ℂ} (hw : 1 < w.re) (hx : 1 < x.re) (hy : 1 < y.re)
    (hz : 1 < z.re) :
    (∑' p : PosQuadVPV,
        1 / ((p.1.1 : ℂ) ^ w * (p.1.2.1 : ℂ) ^ x * (p.1.2.2.1 : ℂ) ^ y *
          (p.1.2.2.2 : ℂ) ^ z)) =
      riemannZeta w * riemannZeta x * riemannZeta y * riemannZeta z /
        riemannZeta (w + x + y + z) := by
  have h8 := study8_zeta_one_div (n := 4) (by decide) (s := ![w, x, y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosQuadVPV,
      1 / ((p.1.1 : ℂ) ^ w * (p.1.2.1 : ℂ) ^ x * (p.1.2.2.1 : ℂ) ^ y *
        (p.1.2.2.2 : ℂ) ^ z)) =
      ∑' a : PosAllVPV 4, 1 / ∏ i, (a.1 i : ℂ) ^ (![w, x, y, z] i) := by
    rw [← quadPosEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [quadPosEquiv, Fin.prod_univ_four, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_four, Fin.sum_univ_four, mul_assoc, add_assoc]

/-- **Study 7 (5D geometric hyperquadrant sum)**: for `‖v‖, ‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`,
`∑_{gcd(a,b,c,d,e)=1, a,b,c,d ≥ 0, e ≥ 1} (v^a w^b x^c y^d z^e) / (1 - v^a w^b x^c y^d z^e) =`
`z / ((1-v)(1-w)(1-x)(1-y)(1-z))`. -/
theorem study7_geom {v w x y z : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∑' p : PosQuintHalfOpenVPV,
        (v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 * z ^ p.1.2.2.2.2) /
          (1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 * z ^ p.1.2.2.2.2)) =
      z / ((1 - v) * (1 - w) * (1 - x) * (1 - y) * (1 - z)) := by
  have h8 := study8_geom (n := 4) (q := ![v, w, x, y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosQuintHalfOpenVPV,
      (v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 * z ^ p.1.2.2.2.2) /
        (1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 * z ^ p.1.2.2.2.2)) =
      ∑' a : PosHalfOpenVPV 4,
        (∏ i, ![v, w, x, y, z] i ^ (a.1 i)) / (1 - ∏ i, ![v, w, x, y, z] i ^ (a.1 i)) := by
    rw [← quintHalfOpenEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [quintHalfOpenEquiv, Fin.prod_univ_five, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_five, mul_assoc]

/-- **Study 7 (5D Dirichlet hyperquadrant sum)**: for `1 < Re v, Re w, Re x, Re y, Re z`,
`∑_{gcd(a,b,c,d,e)=1, a,b,c,d,e ≥ 1} 1 / (a^v b^w c^x d^y e^z) =`
`ζ(v) ζ(w) ζ(x) ζ(y) ζ(z) / ζ(v + w + x + y + z)`. -/
theorem study7_zeta {v w x y z : ℂ} (hv : 1 < v.re) (hw : 1 < w.re) (hx : 1 < x.re)
    (hy : 1 < y.re) (hz : 1 < z.re) :
    (∑' p : PosQuintVPV,
        1 / ((p.1.1 : ℂ) ^ v * (p.1.2.1 : ℂ) ^ w * (p.1.2.2.1 : ℂ) ^ x *
          (p.1.2.2.2.1 : ℂ) ^ y * (p.1.2.2.2.2 : ℂ) ^ z)) =
      riemannZeta v * riemannZeta w * riemannZeta x * riemannZeta y * riemannZeta z /
        riemannZeta (v + w + x + y + z) := by
  have h8 := study8_zeta_one_div (n := 5) (by decide) (s := ![v, w, x, y, z])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : (∑' p : PosQuintVPV,
      1 / ((p.1.1 : ℂ) ^ v * (p.1.2.1 : ℂ) ^ w * (p.1.2.2.1 : ℂ) ^ x *
        (p.1.2.2.2.1 : ℂ) ^ y * (p.1.2.2.2.2 : ℂ) ^ z)) =
      ∑' a : PosAllVPV 5, 1 / ∏ i, (a.1 i : ℂ) ^ (![v, w, x, y, z] i) := by
    rw [← quintPosEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [quintPosEquiv, Fin.prod_univ_five, mul_assoc]
  rw [heq, h8]
  simp [Fin.prod_univ_five, Fin.sum_univ_five, mul_assoc, add_assoc]

end Papers.arxiv_2309_16094
