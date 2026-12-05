module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceCertPoly

/-!
# Certified Quadtree Verifier for `C²` Glide-Symmetric Splines

Builds exact integer and split-`Nat` cell polynomials (`buildCellPolys`, `buildCellPolysN`),
defines the computable pure-`Nat` quadtree certifier (`CertTree`, `checkCertCell`,
`checkCertGrid`), and proves `norm_glideExpHessian_le_of_checkCertGrid`: a `true` certificate plus
tail bound implies `‖glideExpHessian w‖ ≤ M * ‖∇f w‖` everywhere on `ℝ²`.
-/

public section

namespace Papers.arxiv_2305_18471

open scoped BigOperators

/-! ## Section 1: Computable Cell Polynomials and Quadtree Verifier -/

/-- Exact integer certification specification for a `C²` glide-symmetric spline. -/
structure GlideCertSpec where
  /-- Glide half-period in spline grid steps. -/
  Mh : ℕ
  /-- Transverse spline half-grid index bound. -/
  Nh : ℕ
  /-- Integer scale denominator `S_V` for the spline value table. -/
  S_V : ℕ
  /-- Integer geometric denominator `D_geom`. -/
  D_geom : ℤ
  /-- Integer scaled factor for `∂_s u`. -/
  k_s : ℤ
  /-- Integer scaled factor for `∂_t u`. -/
  k_t : ℤ
  /-- Integer scaled factor for `∂_s^2 u`. -/
  k_ss : ℤ
  /-- Integer scaled factor for `∂_s ∂_t u`. -/
  k_st : ℤ
  /-- Integer scaled factor for `∂_t^2 u`. -/
  k_tt : ℤ
  /-- Scaled integer boundary slope `B * ht * S_V`. -/
  Bht_int : ℤ
  /-- Scaled integer drift slope `c_drift`. -/
  cd_int : ℤ
  /-- Integer rounding bound for `c_drift`. -/
  cd_err : ℤ
  /-- Integer rounding bound for spline table entries. -/
  v_err : ℤ
  /-- Rational smoothness bound numerator `M^2`. -/
  M2_num : ℤ
  /-- Rational smoothness bound denominator. -/
  M2_den : ℤ
  /-- Maximum quadtree subdivision depth. -/
  max_depth : ℕ
  deriving Repr, DecidableEq

/-- Computable integer lookup matching `glideCoeff Mh (Nh - 2) Bht_int Vint i j`. -/
@[expose] def gcoeffInt (Mh N0 : ℕ) (Bht_int : ℤ) (Vint : Array (Array ℤ)) (i j : ℤ) : ℤ :=
  if |j| ≤ (N0 : ℤ) then
    if 0 < Mh then
      let im := (i % (Mh : ℤ)).toNat
      let j' := if (i / (Mh : ℤ)) % 2 == 0 then j else -j
      let jidx := (j' + (N0 : ℤ)).toNat
      (Vint.getD im #[]).getD jidx 0
    else 0
  else Bht_int * |j|

/-- Integer bicubic cell polynomials for first and second derivatives of `u`. -/
structure CellPolys where
  /-- Polynomial for `∂_s u`. -/
  pUs : Poly33
  /-- Polynomial for `∂_t u`. -/
  pUt : Poly33
  /-- Polynomial for `∂_s^2 u`. -/
  pUss : Poly33
  /-- Polynomial for `∂_s ∂_t u`. -/
  pUst : Poly33
  /-- Polynomial for `∂_t^2 u`. -/
  pUtt : Poly33
  deriving Repr, DecidableEq

/-- Assemble `CellPolys` on cell `(ks, lt)` from `spec` and `Vint`. -/
@[expose] def buildCellPolys (spec : GlideCertSpec) (Vint : Array (Array ℤ)) (ks lt : ℤ) :
    CellPolys :=
  let N0 := spec.Nh - 2
  Id.run do
    let mut pus := poly33Zero
    let mut put := poly33Zero
    let mut puss := poly33Zero
    let mut pust := poly33Zero
    let mut putt := poly33Zero
    for ip in (List.finRange 4) do
      let bx := b3Poly ip
      let bdx := b3dPoly ip
      let bddx := b3ddPoly ip
      for jq in (List.finRange 4) do
        let v := gcoeffInt spec.Mh N0 spec.Bht_int Vint (ks - 1 + (ip.1 : ℤ))
          (lt - 1 + (jq.1 : ℤ))
        let by_ := b3Poly jq
        let bdy := b3dPoly jq
        let bddy := b3ddPoly jq
        pus := poly33Add pus (poly33Tensor (v * spec.k_s) bdx by_)
        put := poly33Add put (poly33Tensor (v * spec.k_t) bx bdy)
        puss := poly33Add puss (poly33Tensor (v * spec.k_ss) bddx by_)
        pust := poly33Add pust (poly33Tensor (v * spec.k_st) bdx bdy)
        putt := poly33Add putt (poly33Tensor (v * spec.k_tt) bx bddy)
    return ⟨pus, put, puss, pust, putt⟩

/-- Positive/negative `Poly33N` split of `CellPolys` for fast kernel arithmetic. -/
structure CellPolysN where
  /-- Positive part of `pUs`. -/
  pUsPos : Poly33N
  /-- Negative part of `pUs`. -/
  pUsNeg : Poly33N
  /-- Positive part of `pUt`. -/
  pUtPos : Poly33N
  /-- Negative part of `pUt`. -/
  pUtNeg : Poly33N
  /-- Positive part of `pUss`. -/
  pUssPos : Poly33N
  /-- Negative part of `pUss`. -/
  pUssNeg : Poly33N
  /-- Positive part of `pUst`. -/
  pUstPos : Poly33N
  /-- Negative part of `pUst`. -/
  pUstNeg : Poly33N
  /-- Positive part of `pUtt`. -/
  pUttPos : Poly33N
  /-- Negative part of `pUtt`. -/
  pUttNeg : Poly33N
  deriving Repr, DecidableEq

/-- Build `CellPolysN` on cell `(ks, lt)` from `spec` and `Vint`. -/
@[expose] def buildCellPolysN (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (ks lt : ℤ) : CellPolysN :=
  let cp := buildCellPolys spec Vint ks lt
  let us := splitPoly33 cp.pUs
  let ut := splitPoly33 cp.pUt
  let uss := splitPoly33 cp.pUss
  let ust := splitPoly33 cp.pUst
  let utt := splitPoly33 cp.pUtt
  ⟨us.1, us.2, ut.1, ut.2, uss.1, uss.2, ust.1, ust.2, utt.1, utt.2⟩

/-- Pure-`ℕ` precomputed certification parameters derived from `GlideCertSpec`. -/
structure GlideCertSpecN where
  /-- Rational smoothness bound numerator. -/
  M2_num : ℕ
  /-- Rational smoothness bound denominator. -/
  M2_den : ℕ
  /-- Integer scale `36 * S_V * D_geom`. -/
  scale : ℕ
  /-- Squared integer scale `scale^2`. -/
  scale2 : ℕ
  /-- Signed drift integer `(neg, val)`. -/
  cd_int : Bool × ℕ
  /-- Error radius for `∂_s u`. -/
  e_us : ℕ
  /-- Error radius for `∂_t u`. -/
  e_ut : ℕ
  /-- Error radius for `∂_s^2 u`. -/
  e_uss : ℕ
  /-- Error radius for `∂_s ∂_t u`. -/
  e_ust : ℕ
  /-- Error radius for `∂_t^2 u`. -/
  e_utt : ℕ
  deriving Repr, DecidableEq

/-- Precompute `GlideCertSpecN` from a `GlideCertSpec`. -/
@[expose] def toCertSpecN (spec : GlideCertSpec) : GlideCertSpecN :=
  let scale := Nat.mul (Nat.mul 36 spec.S_V) spec.D_geom.toNat
  { M2_num := spec.M2_num.toNat
    M2_den := spec.M2_den.toNat
    scale := scale
    scale2 := Nat.mul scale scale
    cd_int := snOfInt spec.cd_int
    e_us := (|spec.k_s| * 72 * spec.v_err + spec.cd_err).toNat
    e_ut := (|spec.k_t| * 72 * spec.v_err).toNat
    e_uss := (|spec.k_ss| * 180 * spec.v_err).toNat
    e_ust := (|spec.k_st| * 144 * spec.v_err).toNat
    e_utt := (|spec.k_tt| * 180 * spec.v_err).toNat }

/-- Check the `2 × 2` symmetric operator-norm inequality on interval enclosures. -/
@[expose] def checkLeafIntsN (M2_num M2_den scale scale2 : ℕ)
    (us_lo us_hi ut_lo ut_hi uss_lo uss_hi ust_lo ust_hi utt_lo utt_hi : Bool × ℕ) : Bool :=
  let us_mn := snMinAbs us_lo us_hi
  let us_mx := snMaxAbs us_lo us_hi
  let ut_mn := snMinAbs ut_lo ut_hi
  let ut_mx := snMaxAbs ut_lo ut_hi
  let sc : Bool × ℕ := (false, scale)
  let a11_lo := snAdd (snMul uss_lo sc) (false, Nat.mul us_mn us_mn)
  let a11_hi := snAdd (snMul uss_hi sc) (false, Nat.mul us_mx us_mx)
  let a22_lo := snAdd (snMul utt_lo sc) (false, Nat.mul ut_mn ut_mn)
  let a22_hi := snAdd (snMul utt_hi sc) (false, Nat.mul ut_mx ut_mx)
  let p00 := snMul us_lo ut_lo
  let p01 := snMul us_lo ut_hi
  let p10 := snMul us_hi ut_lo
  let p11 := snMul us_hi ut_hi
  let pmin := snMin (snMin p00 p01) (snMin p10 p11)
  let pmax := snMax (snMax p00 p01) (snMax p10 p11)
  let a12_lo := snAdd (snMul ust_lo sc) pmin
  let a12_hi := snAdd (snMul ust_hi sc) pmax
  let a11_mx := snMaxAbs a11_lo a11_hi
  let a22_mx := snMaxAbs a22_lo a22_hi
  let a12_mx := snMaxAbs a12_lo a12_hi
  let ac_mx := snMaxAbs (snAdd a11_lo a22_lo) (snAdd a11_hi a22_hi)
  let R2_D := Nat.mul (Nat.mul M2_num (Nat.add (Nat.mul us_mn us_mn) (Nat.mul ut_mn ut_mn)))
    scale2
  let P_rhs := Nat.mul M2_den (Nat.add (Nat.mul a11_mx a11_mx) (Nat.mul a12_mx a12_mx))
  let Q_rhs := Nat.mul M2_den (Nat.add (Nat.mul a12_mx a12_mx) (Nat.mul a22_mx a22_mx))
  let K_D := Nat.mul (Nat.mul M2_den a12_mx) ac_mx
  Nat.ble P_rhs R2_D &&
  Nat.ble Q_rhs R2_D &&
  Nat.ble (Nat.mul K_D K_D) (Nat.mul (Nat.sub R2_D P_rhs) (Nat.sub R2_D Q_rhs))

/-- Evaluate interval-enclosure certificate check on a single dyadic quadtree leaf. -/
@[expose] def checkLeafN (specN : GlideCertSpecN) (cpN : CellPolysN)
    (xc yc K K2 K6 : ℕ) : Bool :=
  let K3 := Nat.mul K2 K
  let two_xc := Nat.mul 2 xc
  let three_xc := Nat.mul 3 xc
  let three_xc2 := Nat.mul three_xc xc
  let two_yc := Nat.mul 2 yc
  let three_yc := Nat.mul 3 yc
  let three_yc2 := Nat.mul three_yc yc
  let bUs := leafBoundsN cpN.pUsPos cpN.pUsNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    specN.cd_int specN.e_us
  let bUt := leafBoundsN cpN.pUtPos cpN.pUtNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_ut
  let bUss := leafBoundsN cpN.pUssPos cpN.pUssNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_uss
  let bUst := leafBoundsN cpN.pUstPos cpN.pUstNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_ust
  let bUtt := leafBoundsN cpN.pUttPos cpN.pUttNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_utt
  checkLeafIntsN specN.M2_num specN.M2_den specN.scale specN.scale2
    bUs.1 bUs.2 bUt.1 bUt.2 bUss.1 bUss.2 bUst.1 bUst.2 bUtt.1 bUtt.2

/-- Quadtree subdivision certificate tree over `[0, 1]^2`. -/
inductive CertTree where
  | L : CertTree
  | Q : CertTree → CertTree → CertTree → CertTree → CertTree
  deriving Repr, DecidableEq

/-- Recursively verify an interval quadtree `CertTree` over a dyadic subbox. -/
@[expose] def checkCertTree (specN : GlideCertSpecN) (cpN : CellPolysN) :
    CertTree → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .L, ix, iy, K, K2, K6 =>
      checkLeafN specN cpN (Nat.add (Nat.mul 2 ix) 1) (Nat.add (Nat.mul 2 iy) 1) K K2 K6
  | .Q t00 t10 t01 t11, ix, iy, K, K2, K6 =>
      let K' := Nat.mul 2 K
      let K2' := Nat.mul 4 K2
      let K6' := Nat.mul 64 K6
      let ix0 := Nat.mul 2 ix
      let iy0 := Nat.mul 2 iy
      checkCertTree specN cpN t00 ix0 iy0 K' K2' K6' &&
      checkCertTree specN cpN t10 (Nat.add ix0 1) iy0 K' K2' K6' &&
      checkCertTree specN cpN t01 ix0 (Nat.add iy0 1) K' K2' K6' &&
      checkCertTree specN cpN t11 (Nat.add ix0 1) (Nat.add iy0 1) K' K2' K6'

/-- Verify a quadtree certificate for cell `(ks, k - spec.Nh)` using interval enclosures. -/
@[expose] def checkCertCell (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertTree (toCertSpecN spec)
    (buildCellPolysN spec Vint (ks : ℤ) ((k : ℤ) - (spec.Nh : ℤ))) t 0 0 2 4 64

/-- Verify an entire `spec.Mh × (2 * spec.Nh)` quadtree grid using interval enclosures. -/
@[expose] def checkCertGrid (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (trees : Array (Array CertTree)) : Bool :=
  (List.range spec.Mh).all fun ks =>
    let row := trees.getD ks #[]
    (List.range (2 * spec.Nh)).all fun k =>
      checkCertCell spec Vint ks k (row.getD k .L)

/-! ## Section 2: Soundness of `checkCertGrid` and Global `‖D²f‖ ≤ M * ‖∇f‖` -/

theorem gcoeffInt_eq {Mh N0 : ℕ} (hM : 0 < Mh) (Bht_int : ℤ)
    (Vint : Array (Array ℤ)) (i j : ℤ) :
    gcoeffInt Mh N0 Bht_int Vint i j =
      if |j| ≤ (N0 : ℤ) then
        let im := (i % (Mh : ℤ)).toNat
        let j' := if Even (i / (Mh : ℤ)) then j else -j
        let jidx := (j' + (N0 : ℤ)).toNat
        (Vint.getD im #[]).getD jidx 0
      else Bht_int * |j| := by
  dsimp only [gcoeffInt]
  by_cases hj : |j| ≤ (N0 : ℤ)
  · simp only [hj, ↓reduceIte, hM]
    have hev : ((i / (Mh : ℤ)) % 2 == 0) = decide (Even (i / (Mh : ℤ))) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Int.even_iff]
    rw [hev]
    by_cases hE : Even (i / (Mh : ℤ)) <;> simp [hE]
  · simp only [hj, ↓reduceIte]

private theorem cellPolys_correct (spec : GlideCertSpec)
    (hM : 0 < spec.Mh) (_hN : 2 ≤ spec.Nh) (_hSV : 0 < spec.S_V) (hDg : 0 < spec.D_geom)
    (hverr : 0 ≤ spec.v_err) (_hcderr : 0 ≤ spec.cd_err)
    {hs ht c_drift B : ℝ} (_hhs : 0 < hs) (_hht : 0 < ht)
    (hk_s : (spec.k_s : ℝ) / (spec.D_geom : ℝ) = 1 / hs)
    (hk_t : (spec.k_t : ℝ) / (spec.D_geom : ℝ) = 1 / ht)
    (hk_ss : (spec.k_ss : ℝ) / (spec.D_geom : ℝ) = 1 / hs ^ 2)
    (hk_st : (spec.k_st : ℝ) / (spec.D_geom : ℝ) = 1 / (hs * ht))
    (hk_tt : (spec.k_tt : ℝ) / (spec.D_geom : ℝ) = 1 / ht ^ 2)
    (hBht : B * ht * (spec.S_V : ℝ) = (spec.Bht_int : ℝ))
    (Vtab : Fin spec.Mh → Fin (2 * (spec.Nh - 2) + 1) → ℝ)
    (Vint : Array (Array ℤ))
    (hV : ∀ (i : Fin spec.Mh) (j : Fin (2 * (spec.Nh - 2) + 1)),
      |Vtab i j * (spec.S_V : ℝ) - ((Vint.getD i.1 #[]).getD j.1 0 : ℝ)| ≤ (spec.v_err : ℝ))
    (hcd : |c_drift * (36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ)) - (spec.cd_int : ℝ)| ≤
      (spec.cd_err : ℝ))
    {ks lt : ℤ} {s t : ℝ} (hs0 : (ks : ℝ) ≤ s / hs) (hs1 : s / hs ≤ (ks : ℝ) + 1)
    (ht0 : (lt : ℝ) ≤ t / ht) (ht1 : t / ht ≤ (lt : ℝ) + 1) :
    let scale : ℝ := 36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ)
    let ξ : ℝ := s / hs - (ks : ℝ)
    let η : ℝ := t / ht - (lt : ℝ)
    let cp := buildCellPolys spec Vint ks lt
    0 ≤ ξ ∧ ξ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    |scale * glideUs spec.Mh (spec.Nh - 2) hs ht c_drift B Vtab s t -
      (evalPoly33 cp.pUs ξ η + (spec.cd_int : ℝ))| ≤
        (|spec.k_s| * 72 * spec.v_err + spec.cd_err : ℤ) ∧
    |scale * glideUt spec.Mh (spec.Nh - 2) hs ht B Vtab s t - evalPoly33 cp.pUt ξ η| ≤
        (|spec.k_t| * 72 * spec.v_err : ℤ) ∧
    |scale * glideUss spec.Mh (spec.Nh - 2) hs ht B Vtab s t - evalPoly33 cp.pUss ξ η| ≤
        (|spec.k_ss| * 180 * spec.v_err : ℤ) ∧
    |scale * glideUst spec.Mh (spec.Nh - 2) hs ht B Vtab s t - evalPoly33 cp.pUst ξ η| ≤
        (|spec.k_st| * 144 * spec.v_err : ℤ) ∧
    |scale * glideUtt spec.Mh (spec.Nh - 2) hs ht B Vtab s t - evalPoly33 cp.pUtt ξ η| ≤
        (|spec.k_tt| * 180 * spec.v_err : ℤ) := by
  intro scale ξ η cp
  have hξ0 : 0 ≤ ξ := sub_nonneg.mpr hs0
  have hξ1 : ξ ≤ 1 := by dsimp [ξ]; linarith
  have hη0 : 0 ≤ η := sub_nonneg.mpr ht0
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  refine ⟨hξ0, hξ1, hη0, hη1, ?_⟩
  let N0 := spec.Nh - 2
  let cR := glideCoeff spec.Mh N0 (B * ht) Vtab
  let cI := gcoeffInt spec.Mh N0 spec.Bht_int Vint
  have hc_err : ∀ i j : ℤ, |cR i j * (spec.S_V : ℝ) - (cI i j : ℝ)| ≤ (spec.v_err : ℝ) := by
    intro i j
    dsimp only [cR, cI]
    rw [gcoeffInt_eq hM, glideCoeff_def]
    by_cases hj : |j| ≤ (N0 : ℤ)
    · simp only [hj, hM, ↓reduceDIte, ↓reduceIte]
      exact hV _ _
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have heq : B * ht * (|j| : ℝ) * (spec.S_V : ℝ) - ((spec.Bht_int * |j| : ℤ) : ℝ) =
          (B * ht * (spec.S_V : ℝ) - (spec.Bht_int : ℝ)) * (|j| : ℝ) := by
        push_cast; ring
      rw [heq, hBht, sub_self, zero_mul, abs_zero]
      exact_mod_cast hverr
  have hbuild :
      evalPoly33 cp.pUs ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (spec.k_s : ℝ) *
            evalRow4 (b3dPoly ip) ξ * evalRow4 (b3Poly jq) η ∧
      evalPoly33 cp.pUt ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (spec.k_t : ℝ) *
            evalRow4 (b3Poly ip) ξ * evalRow4 (b3dPoly jq) η ∧
      evalPoly33 cp.pUss ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (spec.k_ss : ℝ) *
            evalRow4 (b3ddPoly ip) ξ * evalRow4 (b3Poly jq) η ∧
      evalPoly33 cp.pUst ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (spec.k_st : ℝ) *
            evalRow4 (b3dPoly ip) ξ * evalRow4 (b3dPoly jq) η ∧
      evalPoly33 cp.pUtt ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (spec.k_tt : ℝ) *
            evalRow4 (b3Poly ip) ξ * evalRow4 (b3ddPoly jq) η := by
    have hfold : ∀ (f : Fin 4 → Fin 4 → Poly33),
        evalPoly33 ((List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq => poly33Add acc2 (f ip jq)) acc) poly33Zero) ξ η =
          ∑ ip : Fin 4, ∑ jq : Fin 4, evalPoly33 (f ip jq) ξ η := by
      intro f
      have hinner : ∀ (L : List (Fin 4)) (acc : Poly33) (g : Fin 4 → Poly33),
          evalPoly33 (L.foldl (fun a x => poly33Add a (g x)) acc) ξ η =
            evalPoly33 acc ξ η + (L.map (fun x => evalPoly33 (g x) ξ η)).sum := by
        intro L; induction L with
        | nil => intro acc g; simp
        | cons a t ih =>
            intro acc g
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPoly33_add]; ring
      have houter : ∀ (L : List (Fin 4)) (acc : Poly33),
          evalPoly33 (L.foldl (fun acc ip =>
            (List.finRange 4).foldl (fun acc2 jq => poly33Add acc2 (f ip jq)) acc) acc) ξ η =
            evalPoly33 acc ξ η +
              (L.map (fun ip =>
                ((List.finRange 4).map (fun jq => evalPoly33 (f ip jq) ξ η)).sum)).sum := by
        intro L; induction L with
        | nil => intro acc; simp
        | cons a t ih =>
            intro acc
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih, hinner]; ring
      rw [houter, evalPoly33_zero, zero_add]
      have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
      rw [hfr]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_four]
      ring
    have hcp :
        cp.pUs = (List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq =>
            poly33Add acc2 (poly33Tensor (cI (ks - 1 + (ip.1 : ℤ))
              (lt - 1 + (jq.1 : ℤ)) * spec.k_s) (b3dPoly ip) (b3Poly jq))) acc) poly33Zero ∧
        cp.pUt = (List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq =>
            poly33Add acc2 (poly33Tensor (cI (ks - 1 + (ip.1 : ℤ))
              (lt - 1 + (jq.1 : ℤ)) * spec.k_t) (b3Poly ip) (b3dPoly jq))) acc) poly33Zero ∧
        cp.pUss = (List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq =>
            poly33Add acc2 (poly33Tensor (cI (ks - 1 + (ip.1 : ℤ))
              (lt - 1 + (jq.1 : ℤ)) * spec.k_ss) (b3ddPoly ip) (b3Poly jq))) acc) poly33Zero ∧
        cp.pUst = (List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq =>
            poly33Add acc2 (poly33Tensor (cI (ks - 1 + (ip.1 : ℤ))
              (lt - 1 + (jq.1 : ℤ)) * spec.k_st) (b3dPoly ip) (b3dPoly jq))) acc) poly33Zero ∧
        cp.pUtt = (List.finRange 4).foldl (fun acc ip =>
          (List.finRange 4).foldl (fun acc2 jq =>
            poly33Add acc2 (poly33Tensor (cI (ks - 1 + (ip.1 : ℤ))
              (lt - 1 + (jq.1 : ℤ)) * spec.k_tt) (b3Poly ip) (b3ddPoly jq))) acc) poly33Zero := by
      dsimp only [cp, buildCellPolys, Id.run, N0, cI]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcp.1, hfold]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
      rw [evalPoly33_tensor, Int.cast_mul]
    · rw [hcp.2.1, hfold]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
      rw [evalPoly33_tensor, Int.cast_mul]
    · rw [hcp.2.2.1, hfold]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
      rw [evalPoly33_tensor, Int.cast_mul]
    · rw [hcp.2.2.2.1, hfold]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
      rw [evalPoly33_tensor, Int.cast_mul]
    · rw [hcp.2.2.2.2, hfold]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
      rw [evalPoly33_tensor, Int.cast_mul]
  have sum_cell (φ ψ : ℝ → ℝ) (hφ : ∀ z, 2 ≤ |z| → φ z = 0) (hψ : ∀ z, 2 ≤ |z| → ψ z = 0)
      (P Q : Fin 4 → Row4) (hP : ∀ ip : Fin 4, 6 * φ (ξ + 1 - (ip.1 : ℝ)) = evalRow4 (P ip) ξ)
      (hQ : ∀ jq : Fin 4, 6 * ψ (η + 1 - (jq.1 : ℝ)) = evalRow4 (Q jq) η)
      (k_coeff : ℤ) (coeff_real : ℝ) (hk : (k_coeff : ℝ) / (spec.D_geom : ℝ) = coeff_real)
      (S_P S_Q : ℝ) (hSP : ∑ ip : Fin 4, |evalRow4 (P ip) ξ| ≤ S_P)
      (hSQ : ∑ jq : Fin 4, |evalRow4 (Q jq) η| ≤ S_Q) :
      |scale * coeff_real * splineSum2D cR φ ψ (s / hs) (t / ht) -
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (k_coeff : ℝ) *
            evalRow4 (P ip) ξ * evalRow4 (Q jq) η| ≤
        |(k_coeff : ℝ)| * (spec.v_err : ℝ) * (S_P * S_Q) := by
    have hsp := splineSum2D_eq_cell cR hφ hψ hs0 hs1 ht0 ht1
    have hIcc : ∀ (m : ℤ) (g : ℤ → ℝ),
        ∑ p ∈ Finset.Icc (m - 1) (m + 2), g p = ∑ ip : Fin 4, g (m - 1 + (ip.1 : ℤ)) := by
      intro m g
      have hset : Finset.Icc (m - 1) (m + 2) =
          {m - 1 + 0, m - 1 + 1, m - 1 + 2, m - 1 + 3} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton, Fin.sum_univ_four]
      have h0 : ((0 : Fin 4).1 : ℤ) = 0 := rfl
      have h1 : ((1 : Fin 4).1 : ℤ) = 1 := rfl
      have h2 : ((2 : Fin 4).1 : ℤ) = 2 := rfl
      have h3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
      rw [h0, h1, h2, h3]; ring
    have hsum_real :
        scale * coeff_real * splineSum2D cR φ ψ (s / hs) (t / ht) =
          ∑ ip : Fin 4, ∑ jq : Fin 4,
            (cR (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) * (spec.S_V : ℝ)) *
              (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η := by
      rw [hsp, hIcc ks _]
      have hsub : ∀ i : ℤ, ∑ q ∈ Finset.Icc (lt - 1) (lt + 2),
          cR i q * φ (s / hs - i) * ψ (t / ht - q) =
          ∑ jq : Fin 4, cR i (lt - 1 + (jq.1 : ℤ)) * φ (s / hs - i) *
            ψ (t / ht - ((lt - 1 + (jq.1 : ℤ) : ℤ) : ℝ)) := fun i => hIcc lt _
      simp_rw [hsub]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jq _ => ?_
      have hx_eq : s / hs - ((ks - 1 + (ip.1 : ℤ) : ℤ) : ℝ) = ξ + 1 - (ip.1 : ℝ) := by
        dsimp [ξ]; push_cast; ring
      have hy_eq : t / ht - ((lt - 1 + (jq.1 : ℤ) : ℤ) : ℝ) = η + 1 - (jq.1 : ℝ) := by
        dsimp [η]; push_cast; ring
      rw [hx_eq, hy_eq, ← hP ip, ← hQ jq]
      have hDg_ne : (spec.D_geom : ℝ) ≠ 0 := by exact_mod_cast hDg.ne'
      have hk_eq : (spec.D_geom : ℝ) * coeff_real = (k_coeff : ℝ) := by
        rw [← hk]; field_simp [hDg_ne]
      calc scale * coeff_real * (cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) *
              φ (ξ + 1 - ↑ip.1) * ψ (η + 1 - ↑jq.1))
          = (cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) * (spec.S_V : ℝ)) *
              ((spec.D_geom : ℝ) * coeff_real) * (6 * φ (ξ + 1 - ↑ip.1)) *
              (6 * ψ (η + 1 - ↑jq.1)) := by
            dsimp [scale]; ring
        _ = _ := by rw [hk_eq]
    rw [hsum_real, ← Finset.sum_sub_distrib]
    have hdiff : ∀ ip : Fin 4,
        (∑ jq : Fin 4, (cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) * (spec.S_V : ℝ)) *
          (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η) -
        (∑ jq : Fin 4, (cI (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) : ℝ) *
          (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η) =
        ∑ jq : Fin 4,
          ((cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) * (spec.S_V : ℝ) -
            (cI (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) : ℝ)) *
            (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η) := by
      intro ip; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun jq _ => by ring
    simp_rw [hdiff]
    calc |∑ ip : Fin 4, ∑ jq : Fin 4,
            (cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) * (spec.S_V : ℝ) -
              (cI (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) : ℝ)) *
              (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η|
        ≤ ∑ ip : Fin 4, ∑ jq : Fin 4,
            |(cR (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) * (spec.S_V : ℝ) -
              (cI (ks - 1 + ↑ip.1) (lt - 1 + ↑jq.1) : ℝ)) *
              (k_coeff : ℝ) * evalRow4 (P ip) ξ * evalRow4 (Q jq) η| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ip _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ ip : Fin 4, ∑ jq : Fin 4,
            (spec.v_err : ℝ) * |(k_coeff : ℝ)| * |evalRow4 (P ip) ξ| * |evalRow4 (Q jq) η| := by
          refine Finset.sum_le_sum fun ip _ => Finset.sum_le_sum fun jq _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          gcongr
          exact hc_err _ _
      _ = |(k_coeff : ℝ)| * (spec.v_err : ℝ) *
            (∑ ip : Fin 4, |evalRow4 (P ip) ξ|) * (∑ jq : Fin 4, |evalRow4 (Q jq) η|) := by
          simp_rw [mul_assoc ((spec.v_err : ℝ) * |(k_coeff : ℝ)|)]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ |(k_coeff : ℝ)| * (spec.v_err : ℝ) * (S_P * S_Q) := by
          rw [mul_assoc (|(k_coeff : ℝ)| * (spec.v_err : ℝ))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hSP hSQ (Finset.sum_nonneg fun _ _ =>
            abs_nonneg _) (le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hSP))
            (mul_nonneg (abs_nonneg _) (by exact_mod_cast hverr))
  have h1 := sum_cell b3d b3 (fun _ => b3d_eq_zero_of_abs_ge_two)
    (fun _ => b3_eq_zero_of_abs_ge_two) b3dPoly b3Poly
    (fun ip => evalRow4_b3dPoly hξ0 hξ1 ip) (fun jq => evalRow4_b3Poly hη0 hη1 jq)
    spec.k_s (1 / hs) hk_s 12 6 (sum_abs_b3dPoly_le hξ0 hξ1) (sum_abs_b3Poly_le hη0 hη1)
  have h2 := sum_cell b3 b3d (fun _ => b3_eq_zero_of_abs_ge_two)
    (fun _ => b3d_eq_zero_of_abs_ge_two) b3Poly b3dPoly
    (fun ip => evalRow4_b3Poly hξ0 hξ1 ip) (fun jq => evalRow4_b3dPoly hη0 hη1 jq)
    spec.k_t (1 / ht) hk_t 6 12 (sum_abs_b3Poly_le hξ0 hξ1) (sum_abs_b3dPoly_le hη0 hη1)
  have h3 := sum_cell b3dd b3 (fun _ => b3dd_eq_zero_of_abs_ge_two)
    (fun _ => b3_eq_zero_of_abs_ge_two) b3ddPoly b3Poly
    (fun ip => evalRow4_b3ddPoly hξ0 hξ1 ip) (fun jq => evalRow4_b3Poly hη0 hη1 jq)
    spec.k_ss (1 / hs ^ 2) hk_ss 30 6 (sum_abs_b3ddPoly_le hξ0 hξ1) (sum_abs_b3Poly_le hη0 hη1)
  have h4 := sum_cell b3d b3d (fun _ => b3d_eq_zero_of_abs_ge_two)
    (fun _ => b3d_eq_zero_of_abs_ge_two) b3dPoly b3dPoly
    (fun ip => evalRow4_b3dPoly hξ0 hξ1 ip) (fun jq => evalRow4_b3dPoly hη0 hη1 jq)
    spec.k_st (1 / (hs * ht)) hk_st 12 12 (sum_abs_b3dPoly_le hξ0 hξ1) (sum_abs_b3dPoly_le hη0 hη1)
  have h5 := sum_cell b3 b3dd (fun _ => b3_eq_zero_of_abs_ge_two)
    (fun _ => b3dd_eq_zero_of_abs_ge_two) b3Poly b3ddPoly
    (fun ip => evalRow4_b3Poly hξ0 hξ1 ip) (fun jq => evalRow4_b3ddPoly hη0 hη1 jq)
    spec.k_tt (1 / ht ^ 2) hk_tt 6 30 (sum_abs_b3Poly_le hξ0 hξ1) (sum_abs_b3ddPoly_le hη0 hη1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have htri : scale * glideUs spec.Mh N0 hs ht c_drift B Vtab s t -
        (evalPoly33 cp.pUs ξ η + (spec.cd_int : ℝ)) =
        (scale * (1 / hs) * splineSum2D cR b3d b3 (s / hs) (t / ht) - evalPoly33 cp.pUs ξ η) +
        (c_drift * scale - (spec.cd_int : ℝ)) := by
      rw [glideUs_def]; dsimp only [cR]; ring
    rw [htri]
    have h1' := h1; rw [← hbuild.1] at h1'
    have htri_le := (abs_add_le _ _).trans (add_le_add h1' hcd)
    refine htri_le.trans_eq ?_
    push_cast; ring
  · rw [glideUt_def, hbuild.2.1, ← mul_assoc]
    refine h2.trans_eq ?_; push_cast; ring
  · rw [glideUss_def, hbuild.2.2.1, ← mul_assoc]
    refine h3.trans_eq ?_; push_cast; ring
  · rw [glideUst_def, hbuild.2.2.2.1, ← mul_assoc]
    refine h4.trans_eq ?_; push_cast; ring
  · rw [glideUtt_def, hbuild.2.2.2.2, ← mul_assoc]
    refine h5.trans_eq ?_; push_cast; ring

private theorem checkLeafIntsN_sound {M2_num M2_den scaleN scale2 : ℕ}
    (hscale_pos : 0 < scaleN) (hM2den : 0 < M2_den) (hsc2 : scale2 = scaleN * scaleN)
    (us_lo us_hi ut_lo ut_hi uss_lo uss_hi ust_lo ust_hi utt_lo utt_hi : Bool × ℕ)
    {us_r ut_r uss_r ust_r utt_r : ℝ}
    (hus_lo : (snToInt us_lo : ℝ) ≤ (scaleN : ℝ) * us_r)
    (hus_hi : (scaleN : ℝ) * us_r ≤ (snToInt us_hi : ℝ))
    (hut_lo : (snToInt ut_lo : ℝ) ≤ (scaleN : ℝ) * ut_r)
    (hut_hi : (scaleN : ℝ) * ut_r ≤ (snToInt ut_hi : ℝ))
    (huss_lo : (snToInt uss_lo : ℝ) ≤ (scaleN : ℝ) * uss_r)
    (huss_hi : (scaleN : ℝ) * uss_r ≤ (snToInt uss_hi : ℝ))
    (hust_lo : (snToInt ust_lo : ℝ) ≤ (scaleN : ℝ) * ust_r)
    (hust_hi : (scaleN : ℝ) * ust_r ≤ (snToInt ust_hi : ℝ))
    (hutt_lo : (snToInt utt_lo : ℝ) ≤ (scaleN : ℝ) * utt_r)
    (hutt_hi : (scaleN : ℝ) * utt_r ≤ (snToInt utt_hi : ℝ))
    (hok : checkLeafIntsN M2_num M2_den scaleN scale2 us_lo us_hi ut_lo ut_hi
      uss_lo uss_hi ust_lo ust_hi utt_lo utt_hi = true)
    (vx vy : ℝ) :
    ((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
      ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2 ≤
      ((M2_num : ℝ) / (M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) * (vx ^ 2 + vy ^ 2) := by
  dsimp only [checkLeafIntsN] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hok
  rcases hok with ⟨⟨hP_nat, hQ_nat⟩, hDet_nat⟩
  set scale : ℝ := (scaleN : ℝ)
  have hscale_pos_r : 0 < scale := by dsimp [scale]; exact_mod_cast hscale_pos
  have hus_mn := snMinAbs_le hus_lo hus_hi
  have hus_mx := snMaxAbs_le hus_lo hus_hi
  have hut_mn := snMinAbs_le hut_lo hut_hi
  have hut_mx := snMaxAbs_le hut_lo hut_hi
  set us_mn := snMinAbs us_lo us_hi
  set us_mx := snMaxAbs us_lo us_hi
  set ut_mn := snMinAbs ut_lo ut_hi
  set ut_mx := snMaxAbs ut_lo ut_hi
  have hus_sq_lo : (snToInt (false, us_mn * us_mn) : ℝ) ≤ (scale * us_r) ^ 2 := by
    rw [snToInt_false]; push_cast; rw [← sq_abs (scale * us_r), sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hus_mn
  have hus_sq_hi : (scale * us_r) ^ 2 ≤ (snToInt (false, us_mx * us_mx) : ℝ) := by
    rw [snToInt_false]; push_cast; rw [← sq_abs (scale * us_r), sq]
    exact mul_self_le_mul_self (abs_nonneg _) hus_mx
  have hut_sq_lo : (snToInt (false, ut_mn * ut_mn) : ℝ) ≤ (scale * ut_r) ^ 2 := by
    rw [snToInt_false]; push_cast; rw [← sq_abs (scale * ut_r), sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hut_mn
  have hut_sq_hi : (scale * ut_r) ^ 2 ≤ (snToInt (false, ut_mx * ut_mx) : ℝ) := by
    rw [snToInt_false]; push_cast; rw [← sq_abs (scale * ut_r), sq]
    exact mul_self_le_mul_self (abs_nonneg _) hut_mx
  have hmul := mulRange_sn_le hus_lo hus_hi hut_lo hut_hi
  set a := scale ^ 2 * (uss_r + us_r ^ 2)
  set b := scale ^ 2 * (ust_r + us_r * ut_r)
  set c := scale ^ 2 * (utt_r + ut_r ^ 2)
  have ha_eq : a = (scale * uss_r) * scale + (scale * us_r) ^ 2 := by dsimp [a]; ring
  have hb_eq : b = (scale * ust_r) * scale + (scale * us_r) * (scale * ut_r) := by dsimp [b]; ring
  have hc_eq : c = (scale * utt_r) * scale + (scale * ut_r) ^ 2 := by dsimp [c]; ring
  set sc : Bool × ℕ := (false, scaleN)
  set a11_lo := snAdd (snMul uss_lo sc) (false, us_mn * us_mn)
  set a11_hi := snAdd (snMul uss_hi sc) (false, us_mx * us_mx)
  set a22_lo := snAdd (snMul utt_lo sc) (false, ut_mn * ut_mn)
  set a22_hi := snAdd (snMul utt_hi sc) (false, ut_mx * ut_mx)
  set a12_lo := snAdd (snMul ust_lo sc) (snMin (snMin (snMul us_lo ut_lo) (snMul us_lo ut_hi))
    (snMin (snMul us_hi ut_lo) (snMul us_hi ut_hi)))
  set a12_hi := snAdd (snMul ust_hi sc) (snMax (snMax (snMul us_lo ut_lo) (snMul us_lo ut_hi))
    (snMax (snMul us_hi ut_lo) (snMul us_hi ut_hi)))
  have hsc_int : (snToInt sc : ℝ) = scale := by
    dsimp [sc]; exact Int.cast_natCast scaleN
  have ha_lo : (snToInt a11_lo : ℝ) ≤ a := by
    dsimp [a11_lo]; rw [snToInt_add, snToInt_mul, ha_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right huss_lo hscale_pos_r.le) hus_sq_lo
  have ha_hi : a ≤ (snToInt a11_hi : ℝ) := by
    dsimp [a11_hi]; rw [snToInt_add, snToInt_mul, ha_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right huss_hi hscale_pos_r.le) hus_sq_hi
  have hc_lo : (snToInt a22_lo : ℝ) ≤ c := by
    dsimp [a22_lo]; rw [snToInt_add, snToInt_mul, hc_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right hutt_lo hscale_pos_r.le) hut_sq_lo
  have hc_hi : c ≤ (snToInt a22_hi : ℝ) := by
    dsimp [a22_hi]; rw [snToInt_add, snToInt_mul, hc_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right hutt_hi hscale_pos_r.le) hut_sq_hi
  have hb_lo : (snToInt a12_lo : ℝ) ≤ b := by
    dsimp [a12_lo]; rw [snToInt_add, snToInt_mul, hb_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right hust_lo hscale_pos_r.le) hmul.1
  have hb_hi : b ≤ (snToInt a12_hi : ℝ) := by
    dsimp [a12_hi]; rw [snToInt_add, snToInt_mul, hb_eq]; push_cast
    rw [hsc_int]
    exact add_le_add (mul_le_mul_of_nonneg_right hust_hi hscale_pos_r.le) hmul.2
  have ha_mx := snMaxAbs_le ha_lo ha_hi
  have hc_mx := snMaxAbs_le hc_lo hc_hi
  have hb_mx := snMaxAbs_le hb_lo hb_hi
  have hac_mx := snMaxAbs_le
    (by rw [snToInt_add]; push_cast; linarith : (snToInt (snAdd a11_lo a22_lo) : ℝ) ≤ a + c)
    (by rw [snToInt_add]; push_cast; linarith : a + c ≤ (snToInt (snAdd a11_hi a22_hi) : ℝ))
  set a11_mx := snMaxAbs a11_lo a11_hi
  set a22_mx := snMaxAbs a22_lo a22_hi
  set a12_mx := snMaxAbs a12_lo a12_hi
  set ac_mx := snMaxAbs (snAdd a11_lo a22_lo) (snAdd a11_hi a22_hi)
  set R2_real : ℝ := ((M2_num : ℝ) / (M2_den : ℝ)) * scale ^ 2 *
    ((scale * us_r) ^ 2 + (scale * ut_r) ^ 2)
  have hM2den_r : (0 : ℝ) < (M2_den : ℝ) := by exact_mod_cast hM2den
  set R2_D := M2_num * (us_mn * us_mn + ut_mn * ut_mn) * scale2
  set P_rhs := M2_den * (a11_mx * a11_mx + a12_mx * a12_mx)
  set Q_rhs := M2_den * (a12_mx * a12_mx + a22_mx * a22_mx)
  set K_D := M2_den * a12_mx * ac_mx
  have hR2_lb : (R2_D : ℝ) ≤ (M2_den : ℝ) * R2_real := by
    have hR2_eq : (M2_den : ℝ) * R2_real =
        (M2_num : ℝ) * ((scale * us_r) ^ 2 + (scale * ut_r) ^ 2) * scale ^ 2 := by
      dsimp [R2_real]; field_simp [hM2den_r.ne']
    have hsum_sq : ((us_mn * us_mn + ut_mn * ut_mn : ℕ) : ℝ) ≤
        (scale * us_r) ^ 2 + (scale * ut_r) ^ 2 := by
      rw [snToInt_false] at hus_sq_lo hut_sq_lo
      push_cast at hus_sq_lo hut_sq_lo ⊢
      exact add_le_add hus_sq_lo hut_sq_lo
    rw [hR2_eq]; dsimp [R2_D]; rw [hsc2]
    push_cast at hsum_sq ⊢; rw [← sq scale]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
      (sq_nonneg _)
  have ha2 : a ^ 2 ≤ ((a11_mx * a11_mx : ℕ) : ℝ) := by
    push_cast; rw [← sq_abs a, sq]; exact mul_self_le_mul_self (abs_nonneg a) ha_mx
  have hb2 : b ^ 2 ≤ ((a12_mx * a12_mx : ℕ) : ℝ) := by
    push_cast; rw [← sq_abs b, sq]; exact mul_self_le_mul_self (abs_nonneg b) hb_mx
  have hc2 : c ^ 2 ≤ ((a22_mx * a22_mx : ℕ) : ℝ) := by
    push_cast; rw [← sq_abs c, sq]; exact mul_self_le_mul_self (abs_nonneg c) hc_mx
  have hP_le : ((R2_D - P_rhs : ℕ) : ℝ) ≤ (M2_den : ℝ) * (R2_real - (a ^ 2 + b ^ 2)) := by
    have hadd : a ^ 2 + b ^ 2 ≤ ((a11_mx * a11_mx + a12_mx * a12_mx : ℕ) : ℝ) := by
      have h0 := add_le_add ha2 hb2; push_cast at h0 ⊢; exact h0
    have hsub := mul_le_mul_of_nonneg_left hadd hM2den_r.le
    rw [Nat.cast_sub hP_nat]; dsimp [P_rhs]; push_cast at hsub ⊢; rw [mul_sub]; linarith
  have hQ_le : ((R2_D - Q_rhs : ℕ) : ℝ) ≤ (M2_den : ℝ) * (R2_real - (b ^ 2 + c ^ 2)) := by
    have hadd : b ^ 2 + c ^ 2 ≤ ((a12_mx * a12_mx + a22_mx * a22_mx : ℕ) : ℝ) := by
      have h0 := add_le_add hb2 hc2; push_cast at h0 ⊢; exact h0
    have hsub := mul_le_mul_of_nonneg_left hadd hM2den_r.le
    rw [Nat.cast_sub hQ_nat]; dsimp [Q_rhs]; push_cast at hsub ⊢; rw [mul_sub]; linarith
  have hP_r : 0 ≤ R2_real - (a ^ 2 + b ^ 2) :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg (R2_D - P_rhs)).trans hP_le) hM2den_r
  have hQ_r : 0 ≤ R2_real - (b ^ 2 + c ^ 2) :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg (R2_D - Q_rhs)).trans hQ_le) hM2den_r
  have hDet_r : (b * (a + c)) ^ 2 ≤ (R2_real - (a ^ 2 + b ^ 2)) * (R2_real - (b ^ 2 + c ^ 2)) := by
    have hK_ub : (M2_den : ℝ) ^ 2 * (b * (a + c)) ^ 2 ≤ ((K_D * K_D : ℕ) : ℝ) := by
      have hnn : 0 ≤ (M2_den : ℝ) * (a12_mx : ℝ) * (ac_mx : ℝ) :=
        mul_nonneg (mul_nonneg hM2den_r.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have h1 : (M2_den : ℝ) ^ 2 * (b * (a + c)) ^ 2 ≤
          ((M2_den : ℝ) * (a12_mx : ℝ) * (ac_mx : ℝ)) ^ 2 := by
        have hsq_eq : (M2_den : ℝ) ^ 2 * (b * (a + c)) ^ 2 =
            ((M2_den : ℝ) * (b * (a + c))) ^ 2 := by ring
        rw [hsq_eq, sq_le_sq, abs_of_nonneg hnn]
        calc |(M2_den : ℝ) * (b * (a + c))|
            = (M2_den : ℝ) * |b| * |a + c| := by
              rw [abs_mul, abs_mul, abs_of_pos hM2den_r]; ring
          _ ≤ (M2_den : ℝ) * (a12_mx : ℝ) * (ac_mx : ℝ) := by gcongr
      have h2 : ((M2_den : ℝ) * (a12_mx : ℝ) * (ac_mx : ℝ)) ^ 2 = ((K_D * K_D : ℕ) : ℝ) := by
        dsimp [K_D]; push_cast; ring
      linarith
    have hDet_r : ((K_D * K_D : ℕ) : ℝ) ≤ ((R2_D - P_rhs : ℕ) : ℝ) * ((R2_D - Q_rhs : ℕ) : ℝ) := by
      exact_mod_cast hDet_nat
    have hPQ_lb := mul_le_mul hP_le hQ_le (Nat.cast_nonneg _) (mul_nonneg hM2den_r.le hP_r)
    have hassoc :
        ((M2_den : ℝ) * (R2_real - (a ^ 2 + b ^ 2))) *
          ((M2_den : ℝ) * (R2_real - (b ^ 2 + c ^ 2))) =
        (M2_den : ℝ) ^ 2 * ((R2_real - (a ^ 2 + b ^ 2)) * (R2_real - (b ^ 2 + c ^ 2))) := by
      ring
    exact le_of_mul_le_mul_left ((hK_ub.trans hDet_r).trans (hPQ_lb.trans_eq hassoc))
      (sq_pos_of_pos hM2den_r)
  have hmat := matrix2_opNorm_sq_le (x := vx) (y := vy) hP_r hQ_r hDet_r
  have hscale4 : (0 : ℝ) < scale ^ 4 := by positivity
  have hlhs : (scale ^ 4) * (((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
      ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2) =
      (a * vx + b * vy) ^ 2 + (b * vx + c * vy) ^ 2 := by
    dsimp [a, b, c]; ring
  have hrhs : (scale ^ 4) * (((M2_num : ℝ) / (M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) *
      (vx ^ 2 + vy ^ 2)) = R2_real * (vx ^ 2 + vy ^ 2) := by
    dsimp [R2_real]; ring
  exact le_of_mul_le_mul_left (by rw [hlhs, hrhs]; exact hmat) hscale4

private theorem checkLeafN_sound (spec : GlideCertSpec) (hSV : 0 < spec.S_V) (hDg : 0 < spec.D_geom)
    (hM2den : 0 < spec.M2_den) (hM2num : 0 ≤ spec.M2_num)
    (hverr : 0 ≤ spec.v_err) (hcderr : 0 ≤ spec.cd_err)
    (cp : CellPolys) (cpN : CellPolysN)
    (hcp : poly33NToPoly33 cpN.pUsPos cpN.pUsNeg = cp.pUs ∧
      poly33NToPoly33 cpN.pUtPos cpN.pUtNeg = cp.pUt ∧
      poly33NToPoly33 cpN.pUssPos cpN.pUssNeg = cp.pUss ∧
      poly33NToPoly33 cpN.pUstPos cpN.pUstNeg = cp.pUst ∧
      poly33NToPoly33 cpN.pUttPos cpN.pUttNeg = cp.pUtt)
    {ix iy K K2 K6 : ℕ} (hK : 0 < K) (hK2 : K2 = K * K) (hK6 : K6 = K * K * K * K * K * K)
    (hok : checkLeafN (toCertSpecN spec) cpN (2 * ix + 1) (2 * iy + 1) K K2 K6 = true)
    {us_r ut_r uss_r ust_r utt_r ξ η : ℝ}
    (hξ0 : (2 * (ix : ℝ)) / (K : ℝ) ≤ ξ) (hξ1 : ξ ≤ (2 * (ix : ℝ) + 2) / (K : ℝ))
    (hη0 : (2 * (iy : ℝ)) / (K : ℝ) ≤ η) (hη1 : η ≤ (2 * (iy : ℝ) + 2) / (K : ℝ))
    (hus : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * us_r -
      (evalPoly33 cp.pUs ξ η + (spec.cd_int : ℝ))| ≤
        (|spec.k_s| * 72 * spec.v_err + spec.cd_err : ℤ))
    (hut : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * ut_r - evalPoly33 cp.pUt ξ η| ≤
        (|spec.k_t| * 72 * spec.v_err : ℤ))
    (huss : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * uss_r - evalPoly33 cp.pUss ξ η| ≤
        (|spec.k_ss| * 180 * spec.v_err : ℤ))
    (hust : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * ust_r - evalPoly33 cp.pUst ξ η| ≤
        (|spec.k_st| * 144 * spec.v_err : ℤ))
    (hutt : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * utt_r - evalPoly33 cp.pUtt ξ η| ≤
        (|spec.k_tt| * 180 * spec.v_err : ℤ)) (vx vy : ℝ) :
    ((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
      ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2 ≤
      ((spec.M2_num : ℝ) / (spec.M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) * (vx ^ 2 + vy ^ 2) := by
  dsimp only [checkLeafN] at hok
  set specN := toCertSpecN spec
  have hscN_pos : 0 < specN.scale := by
    dsimp [specN, toCertSpecN]
    have h1 : 0 < spec.D_geom.toNat := Int.lt_toNat.mpr (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by decide) hSV) h1
  have hM2d_pos : 0 < specN.M2_den := by
    dsimp [specN, toCertSpecN]; exact Int.lt_toNat.mpr (by omega)
  have hM2n_cast : (specN.M2_num : ℝ) = (spec.M2_num : ℝ) := by
    dsimp [specN, toCertSpecN]; exact_mod_cast Int.toNat_of_nonneg hM2num
  have hM2d_cast : (specN.M2_den : ℝ) = (spec.M2_den : ℝ) := by
    dsimp [specN, toCertSpecN]; exact_mod_cast Int.toNat_of_nonneg hM2den.le
  have hscN_cast : (specN.scale : ℝ) = 36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) := by
    dsimp [specN, toCertSpecN]
    simp only [Nat.cast_mul]
    have hDg_cast : ((spec.D_geom.toNat : ℕ) : ℝ) = (spec.D_geom : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hDg.le
    rw [hDg_cast]; push_cast; ring
  have hcd_eq : (snToInt specN.cd_int : ℝ) = (spec.cd_int : ℝ) := by
    dsimp [specN, toCertSpecN]; exact_mod_cast snToInt_ofInt spec.cd_int
  have heus : (specN.e_us : ℝ) = ((|spec.k_s| * 72 * spec.v_err + spec.cd_err : ℤ) : ℝ) := by
    dsimp [specN, toCertSpecN]
    have hnn : 0 ≤ |spec.k_s| * 72 * spec.v_err + spec.cd_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heut : (specN.e_ut : ℝ) = ((|spec.k_t| * 72 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toCertSpecN]
    have hnn : 0 ≤ |spec.k_t| * 72 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heuss : (specN.e_uss : ℝ) = ((|spec.k_ss| * 180 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toCertSpecN]
    have hnn : 0 ≤ |spec.k_ss| * 180 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heust : (specN.e_ust : ℝ) = ((|spec.k_st| * 144 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toCertSpecN]
    have hnn : 0 ≤ |spec.k_st| * 144 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heutt : (specN.e_utt : ℝ) = ((|spec.k_tt| * 180 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toCertSpecN]
    have hnn : 0 ≤ |spec.k_tt| * 180 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hsh0 : (snToInt (false, (0 : ℕ)) : ℝ) = 0 := by rw [snToInt_false]; norm_num
  have b_us := leafBoundsN_sound (ix := ix) (iy := iy) hcp.1 hK hK2 rfl hK6
    rfl rfl rfl rfl rfl rfl (val := (specN.scale : ℝ) * us_r) (sh := specN.cd_int)
    (err := specN.e_us) hξ0 hξ1 hη0 hη1 (by rw [hscN_cast, hcd_eq, heus]; exact hus)
  have b_ut := leafBoundsN_sound (ix := ix) (iy := iy) hcp.2.1 hK hK2 rfl hK6
    rfl rfl rfl rfl rfl rfl (val := (specN.scale : ℝ) * ut_r) (sh := (false, 0))
    (err := specN.e_ut) hξ0 hξ1 hη0 hη1 (by rw [hscN_cast, hsh0, add_zero, heut]; exact hut)
  have b_uss := leafBoundsN_sound (ix := ix) (iy := iy) hcp.2.2.1 hK hK2 rfl hK6
    rfl rfl rfl rfl rfl rfl (val := (specN.scale : ℝ) * uss_r) (sh := (false, 0))
    (err := specN.e_uss) hξ0 hξ1 hη0 hη1 (by rw [hscN_cast, hsh0, add_zero, heuss]; exact huss)
  have b_ust := leafBoundsN_sound (ix := ix) (iy := iy) hcp.2.2.2.1 hK hK2 rfl hK6
    rfl rfl rfl rfl rfl rfl (val := (specN.scale : ℝ) * ust_r) (sh := (false, 0))
    (err := specN.e_ust) hξ0 hξ1 hη0 hη1 (by rw [hscN_cast, hsh0, add_zero, heust]; exact hust)
  have b_utt := leafBoundsN_sound (ix := ix) (iy := iy) hcp.2.2.2.2 hK hK2 rfl hK6
    rfl rfl rfl rfl rfl rfl (val := (specN.scale : ℝ) * utt_r) (sh := (false, 0))
    (err := specN.e_utt) hξ0 hξ1 hη0 hη1 (by rw [hscN_cast, hsh0, add_zero, heutt]; exact hutt)
  have hcore := checkLeafIntsN_sound hscN_pos hM2d_pos
    (rfl : specN.scale2 = specN.scale * specN.scale)
    _ _ _ _ _ _ _ _ _ _ b_us.1 b_us.2 b_ut.1 b_ut.2 b_uss.1 b_uss.2 b_ust.1 b_ust.2 b_utt.1 b_utt.2
    hok vx vy
  rwa [hM2n_cast, hM2d_cast] at hcore

private theorem checkCertTree_sound (spec : GlideCertSpec) (hSV : 0 < spec.S_V)
    (hDg : 0 < spec.D_geom) (hM2den : 0 < spec.M2_den) (hM2num : 0 ≤ spec.M2_num)
    (hverr : 0 ≤ spec.v_err) (hcderr : 0 ≤ spec.cd_err)
    (cp : CellPolys) (cpN : CellPolysN)
    (hcp : poly33NToPoly33 cpN.pUsPos cpN.pUsNeg = cp.pUs ∧
      poly33NToPoly33 cpN.pUtPos cpN.pUtNeg = cp.pUt ∧
      poly33NToPoly33 cpN.pUssPos cpN.pUssNeg = cp.pUss ∧
      poly33NToPoly33 cpN.pUstPos cpN.pUstNeg = cp.pUst ∧
      poly33NToPoly33 cpN.pUttPos cpN.pUttNeg = cp.pUtt)
    {us_r ut_r uss_r ust_r utt_r ξ η : ℝ}
    (hus : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * us_r -
      (evalPoly33 cp.pUs ξ η + (spec.cd_int : ℝ))| ≤
        (|spec.k_s| * 72 * spec.v_err + spec.cd_err : ℤ))
    (hut : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * ut_r - evalPoly33 cp.pUt ξ η| ≤
        (|spec.k_t| * 72 * spec.v_err : ℤ))
    (huss : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * uss_r - evalPoly33 cp.pUss ξ η| ≤
        (|spec.k_ss| * 180 * spec.v_err : ℤ))
    (hust : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * ust_r - evalPoly33 cp.pUst ξ η| ≤
        (|spec.k_st| * 144 * spec.v_err : ℤ))
    (hutt : |36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) * utt_r - evalPoly33 cp.pUtt ξ η| ≤
        (|spec.k_tt| * 180 * spec.v_err : ℤ)) (vx vy : ℝ) :
    ∀ (t : CertTree) (ix iy K K2 K6 : ℕ),
      0 < K → K2 = K * K → K6 = K * K * K * K * K * K →
      checkCertTree (toCertSpecN spec) cpN t ix iy K K2 K6 = true →
      (2 * (ix : ℝ)) / (K : ℝ) ≤ ξ → ξ ≤ (2 * (ix : ℝ) + 2) / (K : ℝ) →
      (2 * (iy : ℝ)) / (K : ℝ) ≤ η → η ≤ (2 * (iy : ℝ) + 2) / (K : ℝ) →
      ((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
        ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2 ≤
        ((spec.M2_num : ℝ) / (spec.M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) * (vx ^ 2 + vy ^ 2) := by
  intro t
  induction t with
  | L =>
      intro ix iy K K2 K6 hK hK2 hK6 hok hξ0 hξ1 hη0 hη1
      exact checkLeafN_sound spec hSV hDg hM2den hM2num hverr hcderr cp cpN hcp hK hK2 hK6 hok
        hξ0 hξ1 hη0 hη1 hus hut huss hust hutt vx vy
  | Q t00 t10 t01 t11 ih00 ih10 ih01 ih11 =>
      intro ix iy K K2 K6 hK hK2 hK6 hok hξ0 hξ1 hη0 hη1
      dsimp only [checkCertTree] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨h00, h10⟩, h01⟩, h11⟩
      have hK' : 0 < Nat.mul 2 K := Nat.mul_pos two_pos hK
      have hK2' : Nat.mul 4 K2 = Nat.mul 2 K * Nat.mul 2 K := by
        simp only [Nat.mul_eq, hK2]; ring
      have hK6' : Nat.mul 64 K6 =
          Nat.mul 2 K * Nat.mul 2 K * Nat.mul 2 K * Nat.mul 2 K * Nat.mul 2 K * Nat.mul 2 K := by
        simp only [Nat.mul_eq, hK6]; ring
      have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hl0 (j : ℕ) :
          (2 * ((Nat.mul 2 j : ℕ) : ℝ)) / ((Nat.mul 2 K : ℕ) : ℝ) = (2 * (j : ℝ)) / (K : ℝ) := by
        simp only [Nat.mul_eq]; push_cast; field_simp [hKr.ne']
      have hl1 (j : ℕ) :
          (2 * ((Nat.mul 2 j : ℕ) : ℝ) + 2) / ((Nat.mul 2 K : ℕ) : ℝ) =
            (2 * (j : ℝ) + 1) / (K : ℝ) := by
        simp only [Nat.mul_eq]; push_cast; field_simp [hKr.ne']
      have hr0 (j : ℕ) :
          (2 * ((Nat.add (Nat.mul 2 j) 1 : ℕ) : ℝ)) / ((Nat.mul 2 K : ℕ) : ℝ) =
            (2 * (j : ℝ) + 1) / (K : ℝ) := by
        simp only [Nat.add_eq, Nat.mul_eq]; push_cast; field_simp [hKr.ne']
      have hr1 (j : ℕ) :
          (2 * ((Nat.add (Nat.mul 2 j) 1 : ℕ) : ℝ) + 2) / ((Nat.mul 2 K : ℕ) : ℝ) =
            (2 * (j : ℝ) + 2) / (K : ℝ) := by
        simp only [Nat.add_eq, Nat.mul_eq]; push_cast; field_simp [hKr.ne']; ring
      rcases le_total ξ ((2 * (ix : ℝ) + 1) / (K : ℝ)) with hxL | hxR <;>
        rcases le_total η ((2 * (iy : ℝ) + 1) / (K : ℝ)) with hyL | hyR
      · exact ih00 _ _ _ _ _ hK' hK2' hK6' h00
          ((hl0 ix).symm ▸ hξ0) ((hl1 ix).symm ▸ hxL)
          ((hl0 iy).symm ▸ hη0) ((hl1 iy).symm ▸ hyL)
      · exact ih01 _ _ _ _ _ hK' hK2' hK6' h01
          ((hl0 ix).symm ▸ hξ0) ((hl1 ix).symm ▸ hxL)
          ((hr0 iy).symm ▸ hyR) ((hr1 iy).symm ▸ hη1)
      · exact ih10 _ _ _ _ _ hK' hK2' hK6' h10
          ((hr0 ix).symm ▸ hxR) ((hr1 ix).symm ▸ hξ1)
          ((hl0 iy).symm ▸ hη0) ((hl1 iy).symm ▸ hyL)
      · exact ih11 _ _ _ _ _ hK' hK2' hK6' h11
          ((hr0 ix).symm ▸ hxR) ((hr1 ix).symm ▸ hξ1)
          ((hr0 iy).symm ▸ hyR) ((hr1 iy).symm ▸ hη1)

/-- Global gradient-ratio bound `‖glideExpHessian w‖ ≤ M * ‖∇f w‖` certified from `checkCertGrid`
plus a simple tail bound `√(c_drift^2 + B^2) ≤ M`. -/
theorem norm_glideExpHessian_le_of_checkCertGrid (spec : GlideCertSpec)
    (hM : 0 < spec.Mh) (hN : 2 ≤ spec.Nh) (hSV : 0 < spec.S_V) (hDg : 0 < spec.D_geom)
    (hM2den : 0 < spec.M2_den) (hM2num : 0 ≤ spec.M2_num)
    (hverr : 0 ≤ spec.v_err) (hcderr : 0 ≤ spec.cd_err)
    {hs ht c_drift B C M : ℝ} (hhs : 0 < hs) (hht : 0 < ht) (hC : 0 ≤ C) (hM_nn : 0 ≤ M)
    (hk_s : (spec.k_s : ℝ) / (spec.D_geom : ℝ) = 1 / hs)
    (hk_t : (spec.k_t : ℝ) / (spec.D_geom : ℝ) = 1 / ht)
    (hk_ss : (spec.k_ss : ℝ) / (spec.D_geom : ℝ) = 1 / hs ^ 2)
    (hk_st : (spec.k_st : ℝ) / (spec.D_geom : ℝ) = 1 / (hs * ht))
    (hk_tt : (spec.k_tt : ℝ) / (spec.D_geom : ℝ) = 1 / ht ^ 2)
    (hBht : B * ht * (spec.S_V : ℝ) = (spec.Bht_int : ℝ))
    (Vtab : Fin spec.Mh → Fin (2 * (spec.Nh - 2) + 1) → ℝ)
    (Vint : Array (Array ℤ))
    (hV : ∀ (i : Fin spec.Mh) (j : Fin (2 * (spec.Nh - 2) + 1)),
      |Vtab i j * (spec.S_V : ℝ) - ((Vint.getD i.1 #[]).getD j.1 0 : ℝ)| ≤ (spec.v_err : ℝ))
    (hcd : |c_drift * (36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ)) - (spec.cd_int : ℝ)| ≤
      (spec.cd_err : ℝ))
    (hM2 : (spec.M2_num : ℝ) / (spec.M2_den : ℝ) ≤ M ^ 2)
    (htail : c_drift ^ 2 + B ^ 2 ≤ M ^ 2)
    (trees : Array (Array CertTree))
    (hgrid : checkCertGrid spec Vint trees = true) :
    ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖glideExpHessian spec.Mh (spec.Nh - 2) hs ht c_drift B C Vtab w‖ ≤
        M * ‖(C * Real.exp (glideU spec.Mh (spec.Nh - 2) hs ht c_drift B Vtab
              (w.ofLp 0) (w.ofLp 1))) •
            WithLp.toLp 2
              ![glideUs spec.Mh (spec.Nh - 2) hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1),
                glideUt spec.Mh (spec.Nh - 2) hs ht B Vtab (w.ofLp 0) (w.ofLp 1)]‖ := by
  intro w
  let N0 := spec.Nh - 2
  set s := w.ofLp 0
  set t := w.ofLp 1
  let us := glideUs spec.Mh N0 hs ht c_drift B Vtab s t
  let ut := glideUt spec.Mh N0 hs ht B Vtab s t
  let uss := glideUss spec.Mh N0 hs ht B Vtab s t
  let ust := glideUst spec.Mh N0 hs ht B Vtab s t
  let utt := glideUtt spec.Mh N0 hs ht B Vtab s t
  have hcw_nn : 0 ≤ C * Real.exp (glideU spec.Mh N0 hs ht c_drift B Vtab s t) :=
    mul_nonneg hC (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg _)) fun v => ?_
  rw [glideExpHessian_apply]
  have hnorm_lhs :
      ‖(C * Real.exp (glideU spec.Mh N0 hs ht c_drift B Vtab s t)) •
        WithLp.toLp 2 ![(uss + us ^ 2) * v.ofLp 0 + (ust + us * ut) * v.ofLp 1,
          (ust + us * ut) * v.ofLp 0 + (utt + ut ^ 2) * v.ofLp 1]‖ =
      (C * Real.exp (glideU spec.Mh N0 hs ht c_drift B Vtab s t)) *
        Real.sqrt (((uss + us ^ 2) * v.ofLp 0 + (ust + us * ut) * v.ofLp 1) ^ 2 +
          ((ust + us * ut) * v.ofLp 0 + (utt + ut ^ 2) * v.ofLp 1) ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hcw_nn, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm_rhs :
      M * ‖(C * Real.exp (glideU spec.Mh N0 hs ht c_drift B Vtab s t)) •
          WithLp.toLp 2 ![us, ut]‖ * ‖v‖ =
      (C * Real.exp (glideU spec.Mh N0 hs ht c_drift B Vtab s t)) *
        (M * Real.sqrt (us ^ 2 + ut ^ 2) * Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg hcw_nn, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm_lhs, hnorm_rhs]
  refine mul_le_mul_of_nonneg_left ?_ hcw_nn
  rw [← Real.sqrt_sq hM_nn, ← Real.sqrt_mul (sq_nonneg M),
    ← Real.sqrt_mul (mul_nonneg (sq_nonneg M) (by positivity))]
  refine Real.sqrt_le_sqrt ?_
  have hbox_fund : ∀ (s₀ t₀ vx vy : ℝ), 0 ≤ s₀ → s₀ ≤ (spec.Mh : ℝ) * hs →
      let us0 := glideUs spec.Mh N0 hs ht c_drift B Vtab s₀ t₀
      let ut0 := glideUt spec.Mh N0 hs ht B Vtab s₀ t₀
      let uss0 := glideUss spec.Mh N0 hs ht B Vtab s₀ t₀
      let ust0 := glideUst spec.Mh N0 hs ht B Vtab s₀ t₀
      let utt0 := glideUtt spec.Mh N0 hs ht B Vtab s₀ t₀
      ((uss0 + us0 ^ 2) * vx + (ust0 + us0 * ut0) * vy) ^ 2 +
        ((ust0 + us0 * ut0) * vx + (utt0 + ut0 ^ 2) * vy) ^ 2 ≤
        M ^ 2 * (us0 ^ 2 + ut0 ^ 2) * (vx ^ 2 + vy ^ 2) := by
    intro s₀ t₀ vx vy hs₀_ge hs₀_le us0 ut0 uss0 ust0 utt0
    by_cases ht₀_tail : (spec.Nh : ℝ) * ht ≤ |t₀|
    · have hN0_eq : ((N0 + 2 : ℕ) : ℝ) * ht = (spec.Nh : ℝ) * ht := by
        dsimp [N0]; rw [Nat.sub_add_cancel hN]
      have htd := glideU_tail_derivs hM hhs hht Vtab (c_drift := c_drift) (B := B)
        (s := s₀) (t := t₀) (by rw [hN0_eq]; exact ht₀_tail)
      rcases htd with ⟨hus_t, hut_t, huss_t, hust_t, hutt_t⟩
      dsimp only [us0, ut0, uss0, ust0, utt0]
      rw [hus_t, hut_t, huss_t, hust_t, hutt_t, zero_add, zero_add, zero_add]
      set sg0 : ℝ := if 0 ≤ t₀ then 1 else -1
      have hut_sq : (sg0 * B) ^ 2 = B ^ 2 := by dsimp [sg0]; split_ifs <;> ring
      have hcs : (c_drift * vx + sg0 * B * vy) ^ 2 ≤ (c_drift ^ 2 + B ^ 2) * (vx ^ 2 + vy ^ 2) := by
        have hid : (c_drift ^ 2 + B ^ 2) * (vx ^ 2 + vy ^ 2) - (c_drift * vx + sg0 * B * vy) ^ 2 =
            (c_drift * vy - sg0 * B * vx) ^ 2 := by
          rw [← hut_sq]; ring
        linarith [sq_nonneg (c_drift * vy - sg0 * B * vx)]
      calc (c_drift ^ 2 * vx + c_drift * (sg0 * B) * vy) ^ 2 +
            (c_drift * (sg0 * B) * vx + (sg0 * B) ^ 2 * vy) ^ 2
          = (c_drift ^ 2 + B ^ 2) * (c_drift * vx + sg0 * B * vy) ^ 2 := by
            rw [← hut_sq]; ring
        _ ≤ (c_drift ^ 2 + B ^ 2) * ((c_drift ^ 2 + B ^ 2) * (vx ^ 2 + vy ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ M ^ 2 * ((c_drift ^ 2 + B ^ 2) * (vx ^ 2 + vy ^ 2)) :=
            mul_le_mul_of_nonneg_right htail (by positivity)
        _ = M ^ 2 * (c_drift ^ 2 + (sg0 * B) ^ 2) * (vx ^ 2 + vy ^ 2) := by
            rw [hut_sq]; ring
    · have ht₀_abs : |t₀| < (spec.Nh : ℝ) * ht := lt_of_not_ge ht₀_tail
      obtain ⟨ht₀_lo, ht₀_hi⟩ := abs_lt.mp ht₀_abs
      have hs_div0 : 0 ≤ s₀ / hs := div_nonneg hs₀_ge hhs.le
      have hs_div1 : s₀ / hs ≤ (spec.Mh : ℝ) := (div_le_iff₀ hhs).mpr hs₀_le
      have ht_div0 : -((spec.Nh : ℝ)) < t₀ / ht := (lt_div_iff₀ hht).mpr (by linarith)
      have ht_div1 : t₀ / ht < (spec.Nh : ℝ) := (div_lt_iff₀ hht).mpr ht₀_hi
      have hks_bounds : ∃ ks : ℕ, ks < spec.Mh ∧
          (ks : ℝ) ≤ s₀ / hs ∧ s₀ / hs ≤ (ks : ℝ) + 1 := by
        by_cases htop : s₀ / hs = (spec.Mh : ℝ)
        · have hsub : ((spec.Mh - 1 : ℕ) : ℝ) = (spec.Mh : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hM), Nat.cast_one]
          refine ⟨spec.Mh - 1, Nat.sub_lt hM zero_lt_one, ?_, ?_⟩
          · rw [hsub, htop]; linarith
          · rw [hsub, htop]; linarith
        · have hlt : s₀ / hs < (spec.Mh : ℝ) := lt_of_le_of_ne hs_div1 htop
          have hfl_nn : 0 ≤ ⌊s₀ / hs⌋ := Int.floor_nonneg.mpr hs_div0
          have hfl_lt : ⌊s₀ / hs⌋ < (spec.Mh : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
          have hcast : ((⌊s₀ / hs⌋.toNat : ℕ) : ℝ) = (⌊s₀ / hs⌋ : ℝ) := by
            have h1 : (⌊s₀ / hs⌋.toNat : ℤ) = ⌊s₀ / hs⌋ := Int.toNat_of_nonneg hfl_nn
            exact_mod_cast h1
          refine ⟨⌊s₀ / hs⌋.toNat, by omega, ?_, ?_⟩
          · rw [hcast]; exact Int.floor_le _
          · rw [hcast]; exact (Int.lt_floor_add_one _).le
      have hlt_bounds : ∃ lt : ℤ, -(spec.Nh : ℤ) ≤ lt ∧ lt < (spec.Nh : ℤ) ∧
          (lt : ℝ) ≤ t₀ / ht ∧ t₀ / ht ≤ (lt : ℝ) + 1 := by
        refine ⟨⌊t₀ / ht⌋, Int.le_floor.mpr (by exact_mod_cast ht_div0.le),
          Int.floor_lt.mpr (by exact_mod_cast ht_div1), Int.floor_le _,
          (Int.lt_floor_add_one _).le⟩
      obtain ⟨ks, hks_lt, hks0, hks1⟩ := hks_bounds
      obtain ⟨lt, hlt_lo, hlt_hi, hlt0, hlt1⟩ := hlt_bounds
      dsimp only [checkCertGrid] at hgrid
      have hk_nat : (lt + (spec.Nh : ℤ)).toNat < 2 * spec.Nh := by
        zify; rw [Int.toNat_of_nonneg (by omega)]; omega
      have hgrid1 := List.all_eq_true.mp hgrid ks (List.mem_range.mpr hks_lt)
      have hcell_ok := List.all_eq_true.mp hgrid1 _ (List.mem_range.mpr hk_nat)
      dsimp only [checkCertCell] at hcell_ok
      have hlt_eq : ((lt + (spec.Nh : ℤ)).toNat : ℤ) - (spec.Nh : ℤ) = lt := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hlt_eq] at hcell_ok
      have hcp := cellPolys_correct spec hM hN hSV hDg hverr hcderr hhs hht
        hk_s hk_t hk_ss hk_st hk_tt hBht Vtab Vint hV hcd
        (ks := (ks : ℤ)) (lt := lt) (s := s₀) (t := t₀)
        (by exact_mod_cast hks0) (by exact_mod_cast hks1) hlt0 hlt1
      rcases hcp with ⟨hξ0, hξ1, hη0, hη1, hus_c, hut_c, huss_c, hust_c, hutt_c⟩
      have hcpN : poly33NToPoly33 (buildCellPolysN spec Vint (ks : ℤ) lt).pUsPos
            (buildCellPolysN spec Vint (ks : ℤ) lt).pUsNeg =
            (buildCellPolys spec Vint (ks : ℤ) lt).pUs ∧
          poly33NToPoly33 (buildCellPolysN spec Vint (ks : ℤ) lt).pUtPos
            (buildCellPolysN spec Vint (ks : ℤ) lt).pUtNeg =
            (buildCellPolys spec Vint (ks : ℤ) lt).pUt ∧
          poly33NToPoly33 (buildCellPolysN spec Vint (ks : ℤ) lt).pUssPos
            (buildCellPolysN spec Vint (ks : ℤ) lt).pUssNeg =
            (buildCellPolys spec Vint (ks : ℤ) lt).pUss ∧
          poly33NToPoly33 (buildCellPolysN spec Vint (ks : ℤ) lt).pUstPos
            (buildCellPolysN spec Vint (ks : ℤ) lt).pUstNeg =
            (buildCellPolys spec Vint (ks : ℤ) lt).pUst ∧
          poly33NToPoly33 (buildCellPolysN spec Vint (ks : ℤ) lt).pUttPos
            (buildCellPolysN spec Vint (ks : ℤ) lt).pUttNeg =
            (buildCellPolys spec Vint (ks : ℤ) lt).pUtt := by
        dsimp only [buildCellPolysN]
        exact ⟨splitPoly33_sound _, splitPoly33_sound _, splitPoly33_sound _,
          splitPoly33_sound _, splitPoly33_sound _⟩
      have hbox := checkCertTree_sound spec hSV hDg hM2den hM2num hverr hcderr
        (buildCellPolys spec Vint (ks : ℤ) lt) (buildCellPolysN spec Vint (ks : ℤ) lt) hcpN
        hus_c hut_c huss_c hust_c hutt_c vx vy
        ((trees.getD ks #[]).getD (lt + (spec.Nh : ℤ)).toNat .L)
        0 0 2 4 64 (by norm_num) (by norm_num) (by norm_num) hcell_ok
        (by simpa using hξ0) (by simpa using hξ1)
        (by simpa using hη0) (by simpa using hη1)
      have hM2_le : ((spec.M2_num : ℝ) / (spec.M2_den : ℝ)) * (us0 ^ 2 + ut0 ^ 2) *
            (vx ^ 2 + vy ^ 2) ≤
          M ^ 2 * (us0 ^ 2 + ut0 ^ 2) * (vx ^ 2 + vy ^ 2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 (by positivity))
          (by positivity)
      exact hbox.trans hM2_le
  have hper := glideU_periodic_derivs hM hhs hht Vtab (c_drift := c_drift) (B := B) s t
  rcases hper with ⟨hs₀_ge, hs₀_le, hus_eq, hut_eq, huss_eq, hust_eq, hutt_eq⟩
  set S := (spec.Mh : ℝ) * hs
  set q := ⌊s / S⌋
  set s₀ := s - (q : ℝ) * S
  set t₀ := if Even q then t else -t
  set sg : ℝ := if Even q then 1 else -1
  have hfund := hbox_fund s₀ t₀ (v.ofLp 0) (sg * v.ofLp 1) hs₀_ge hs₀_le
  dsimp only at hfund
  rw [mul_assoc (M ^ 2)] at hfund
  dsimp only [us, ut, uss, ust, utt]
  rw [hus_eq, hut_eq, huss_eq, hust_eq, hutt_eq]
  set us0 := glideUs spec.Mh N0 hs ht c_drift B Vtab s₀ t₀
  set ut0 := glideUt spec.Mh N0 hs ht B Vtab s₀ t₀
  set uss0 := glideUss spec.Mh N0 hs ht B Vtab s₀ t₀
  set ust0 := glideUst spec.Mh N0 hs ht B Vtab s₀ t₀
  set utt0 := glideUtt spec.Mh N0 hs ht B Vtab s₀ t₀
  have hL :
      ((uss0 + us0 ^ 2) * v.ofLp 0 + (sg * ust0 + us0 * (sg * ut0)) * v.ofLp 1) ^ 2 +
        ((sg * ust0 + us0 * (sg * ut0)) * v.ofLp 0 + (utt0 + (sg * ut0) ^ 2) * v.ofLp 1) ^ 2 =
      ((uss0 + us0 ^ 2) * v.ofLp 0 + (ust0 + us0 * ut0) * (sg * v.ofLp 1)) ^ 2 +
        ((ust0 + us0 * ut0) * v.ofLp 0 + (utt0 + ut0 ^ 2) * (sg * v.ofLp 1)) ^ 2 := by
    by_cases hE : Even q
    · simp [sg, hE]
    · simp [sg, hE]; ring
  have hR : (us0 ^ 2 + (sg * ut0) ^ 2) * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) =
      (us0 ^ 2 + ut0 ^ 2) * ((v.ofLp 0) ^ 2 + (sg * v.ofLp 1) ^ 2) := by
    by_cases hE : Even q <;> simp [sg, hE]
  rw [mul_assoc (M ^ 2), hL, hR]
  exact hfund

end Papers.arxiv_2305_18471
