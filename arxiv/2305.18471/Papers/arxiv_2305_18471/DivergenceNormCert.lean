module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceCert

/-!
# First-Order Affine Quadtree Verifier for `C²` Glide-Symmetric Splines

Implements pure-`Nat` first-order affine arithmetic (`Aff2N`) with fixed denominator `Q_aff`
over dyadic quadtree subboxes `(u, v) ∈ [-1, 1]²`, preserving linear correlations across `us`,
`ut`, `uss`, `ust`, and `utt`, together with a complete soundness proof
`norm_glideExpHessian_le_of_checkCertGridAff` bounding `‖D²f‖ ≤ M * ‖∇f‖` globally on `ℝ²`.
-/

public section

namespace Papers.arxiv_2305_18471

open scoped BigOperators

/-! ## Section 1: Pure-`Nat` Signed Helpers and First-Order Affine Arithmetic `Aff2N` -/

/-- Negation of a signed natural `(Bool × ℕ)`. -/
@[expose] def snNeg (a : Bool × ℕ) : Bool × ℕ :=
  (!a.1, a.2)

/-- Signed natural difference `(a : ℤ) - (b : ℤ)`. -/
@[expose] def snSubNat (a b : ℕ) : Bool × ℕ :=
  if Nat.ble b a then (false, Nat.sub a b) else (true, Nat.sub b a)

/-- Truncating division of a signed natural by `d > 0`, returning `(quotient, |remainder|)`. -/
@[expose] def snDivRem (a : Bool × ℕ) (d : ℕ) : (Bool × ℕ) × ℕ :=
  ((a.1, Nat.div a.2 d), Nat.mod a.2 d)

/-- Ceiling division `⌈a / d⌉` on `ℕ` for `d > 0`. -/
@[expose] def snCdiv1 (a d : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add a d) 1) d

/-- First-order affine form `c0 + cu * u + cv * v ± rad` scaled by integer denominator `Q`. -/
structure Aff2N where
  /-- Constant coefficient. -/
  c0 : Bool × ℕ
  /-- Linear `u` coefficient. -/
  cu : Bool × ℕ
  /-- Linear `v` coefficient. -/
  cv : Bool × ℕ
  /-- Nonnegative remainder radius. -/
  rad : ℕ
  deriving Repr, DecidableEq

/-- Affine form invariant on `(u, v) ∈ [-1, 1]²`: `|Q * x - (c0 + cu*u + cv*v)| ≤ rad`. -/
@[expose] def Aff2Ok (Q : ℕ) (a : Aff2N) (x u v : ℝ) : Prop :=
  |(Q : ℝ) * x - ((snToInt a.c0 : ℝ) + (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v)| ≤
    (a.rad : ℝ)

/-- Add two affine forms `Aff2N`. -/
@[expose] def affAdd (a b : Aff2N) : Aff2N :=
  ⟨snAdd a.c0 b.c0, snAdd a.cu b.cu, snAdd a.cv b.cv, Nat.add a.rad b.rad⟩

/-- Subtract two affine forms `Aff2N`. -/
@[expose] def affSub (a b : Aff2N) : Aff2N :=
  ⟨snAdd a.c0 (snNeg b.c0), snAdd a.cu (snNeg b.cu), snAdd a.cv (snNeg b.cv),
    Nat.add a.rad b.rad⟩

/-- Scale an `Aff2N` by a natural number `k`. -/
@[expose] def affScaleNat (k : ℕ) (a : Aff2N) : Aff2N :=
  ⟨snMul (false, k) a.c0, snMul (false, k) a.cu, snMul (false, k) a.cv, Nat.mul k a.rad⟩

/-- Multiply two `Aff2N` forms scaled by denominator `Q`. -/
@[expose] def affMul (Q : ℕ) (a b : Aff2N) : Aff2N :=
  let Ra := Nat.add (Nat.add a.cu.2 a.cv.2) a.rad
  let Rb := Nat.add (Nat.add b.cu.2 b.cv.2) b.rad
  let C0 := snMul a.c0 b.c0
  let Cu := snAdd (snMul a.c0 b.cu) (snMul b.c0 a.cu)
  let Cv := snAdd (snMul a.c0 b.cv) (snMul b.c0 a.cv)
  let r0 := snDivRem C0 Q
  let ru := snDivRem Cu Q
  let rv := snDivRem Cv Q
  let E := Nat.add
    (Nat.add (Nat.mul a.c0.2 b.rad) (Nat.mul b.c0.2 a.rad))
    (Nat.add (Nat.mul Ra Rb) (Nat.add r0.2 (Nat.add ru.2 rv.2)))
  ⟨r0.1, ru.1, rv.1, snCdiv1 E Q⟩

/-- Decide whether an `Aff2N` form is everywhere nonnegative on `[-1, 1]^2`. -/
@[expose] def affNonneg (a : Aff2N) : Bool :=
  snLe (false, Nat.add (Nat.add a.cu.2 a.cv.2) a.rad) a.c0

/-- Build a first-order affine enclosure `Aff2N` from split bicubic polynomials on a box. -/
@[expose] def affFromPolyN (Q scale : ℕ) (pPos pNeg : Poly33N)
    (xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6 : ℕ)
    (sh : Bool × ℕ) (err : ℕ) : Aff2N :=
  let qP := shiftPoly33N pPos
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  let qN := shiftPoly33N pNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  let rem : ℕ :=
    Nat.add
      (Nat.add (Nat.add (natDiffAbs qP.r0.c2 qN.r0.c2) (natDiffAbs qP.r0.c3 qN.r0.c3))
        (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2)))
      (Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0))
          (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2)))
        (Nat.add
          (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0))
          (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1)
            (Nat.add (natDiffAbs qP.r3.c2 qN.r3.c2) (natDiffAbs qP.r3.c3 qN.r3.c3)))))
  let q00 := snSubNat qP.r0.c0 qN.r0.c0
  let q10 := snSubNat qP.r1.c0 qN.r1.c0
  let q01 := snSubNat qP.r0.c1 qN.r0.c1
  let C0 := snMul (false, Q) (snAdd q00 (snMul (false, K6) sh))
  let Cu := snMul (false, Q) q10
  let Cv := snMul (false, Q) q01
  let D := Nat.mul scale K6
  let r0 := snDivRem C0 D
  let ru := snDivRem Cu D
  let rv := snDivRem Cv D
  let E := Nat.add (Nat.mul Q (Nat.add rem (Nat.mul K6 err)))
    (Nat.add r0.2 (Nat.add ru.2 rv.2))
  ⟨r0.1, ru.1, rv.1, snCdiv1 E D⟩

/-! ## Section 2: Direct Cell Polynomials and Affine Quadtree Verifier -/

/-- Sum the four spline basis terms for row `ip` on cell `(ks, lt)`. -/
@[expose] def cellRowTerm (Mh N0 : ℕ) (Bht_int : ℤ) (Vint : Array (Array ℤ))
    (ks lt k_coeff : ℤ) (rx ry : Fin 4 → Row4) (ip : Fin 4) : Poly33 :=
  let i := ks - 1 + (ip.1 : ℤ)
  let bxi := rx ip
  let p0 := poly33Tensor (gcoeffInt Mh N0 Bht_int Vint i (lt - 1) * k_coeff) bxi (ry 0)
  let p1 := poly33Tensor (gcoeffInt Mh N0 Bht_int Vint i lt * k_coeff) bxi (ry 1)
  let p2 := poly33Tensor (gcoeffInt Mh N0 Bht_int Vint i (lt + 1) * k_coeff) bxi (ry 2)
  let p3 := poly33Tensor (gcoeffInt Mh N0 Bht_int Vint i (lt + 2) * k_coeff) bxi (ry 3)
  poly33Add (poly33Add p0 p1) (poly33Add p2 p3)

/-- Sum the sixteen tensor-product spline basis terms on cell `(ks, lt)`. -/
@[expose] def cellPolySum (Mh N0 : ℕ) (Bht_int : ℤ) (Vint : Array (Array ℤ))
    (ks lt k_coeff : ℤ) (rx ry : Fin 4 → Row4) : Poly33 :=
  poly33Add
    (poly33Add (cellRowTerm Mh N0 Bht_int Vint ks lt k_coeff rx ry 0)
      (cellRowTerm Mh N0 Bht_int Vint ks lt k_coeff rx ry 1))
    (poly33Add (cellRowTerm Mh N0 Bht_int Vint ks lt k_coeff rx ry 2)
      (cellRowTerm Mh N0 Bht_int Vint ks lt k_coeff rx ry 3))

/-- Direct unrolled `CellPolys` construction for fast affine quadtree reduction. -/
@[expose] def buildCellPolysAff (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (ks lt : ℤ) : CellPolys :=
  let N0 := spec.Nh - 2
  ⟨cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt spec.k_s b3dPoly b3Poly,
   cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt spec.k_t b3Poly b3dPoly,
   cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt spec.k_ss b3ddPoly b3Poly,
   cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt spec.k_st b3dPoly b3dPoly,
   cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt spec.k_tt b3Poly b3ddPoly⟩

/-- Direct unrolled `CellPolysN` split for fast affine quadtree reduction. -/
@[expose] def buildCellPolysNAff (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (ks lt : ℤ) : CellPolysN :=
  let cp := buildCellPolysAff spec Vint ks lt
  let us := splitPoly33 cp.pUs
  let ut := splitPoly33 cp.pUt
  let uss := splitPoly33 cp.pUss
  let ust := splitPoly33 cp.pUst
  let utt := splitPoly33 cp.pUtt
  ⟨us.1, us.2, ut.1, ut.2, uss.1, uss.2, ust.1, ust.2, utt.1, utt.2⟩

/-- Direct `GlideCertSpecN` parameters for affine quadtree verification. -/
@[expose] def toAffSpecN (spec : GlideCertSpec) : GlideCertSpecN :=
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

/-- Check the `2 × 2` symmetric operator-norm inequality via affine arithmetic `Aff2N`. -/
@[expose] def checkLeafAffIntsN (Q M2_num M2_den : ℕ) (us ut uss ust utt : Aff2N) : Bool :=
  let us2 := affMul Q us us
  let ut2 := affMul Q ut ut
  let a11 := affAdd uss us2
  let a12 := affAdd ust (affMul Q us ut)
  let a22 := affAdd utt ut2
  let gn2 := affAdd us2 ut2
  let R2_D := affScaleNat M2_num gn2
  let a11_2 := affMul Q a11 a11
  let a12_2 := affMul Q a12 a12
  let a22_2 := affMul Q a22 a22
  let P_D := affSub R2_D (affScaleNat M2_den (affAdd a11_2 a12_2))
  let Q_D := affSub R2_D (affScaleNat M2_den (affAdd a12_2 a22_2))
  let K_D := affScaleNat M2_den (affMul Q a12 (affAdd a11 a22))
  let Det_D := affSub (affMul Q P_D Q_D) (affMul Q K_D K_D)
  affNonneg P_D && affNonneg Q_D && affNonneg Det_D

/-- Evaluate affine-arithmetic certificate check on a single dyadic quadtree leaf. -/
@[expose] def checkLeafAffN (Q : ℕ) (specN : GlideCertSpecN) (cpN : CellPolysN)
    (xc yc K K2 K6 : ℕ) : Bool :=
  let K3 := Nat.mul K2 K
  let two_xc := Nat.mul 2 xc
  let three_xc := Nat.mul 3 xc
  let three_xc2 := Nat.mul three_xc xc
  let two_yc := Nat.mul 2 yc
  let three_yc := Nat.mul 3 yc
  let three_yc2 := Nat.mul three_yc yc
  let us := affFromPolyN Q specN.scale cpN.pUsPos cpN.pUsNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    specN.cd_int specN.e_us
  let ut := affFromPolyN Q specN.scale cpN.pUtPos cpN.pUtNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_ut
  let uss := affFromPolyN Q specN.scale cpN.pUssPos cpN.pUssNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_uss
  let ust := affFromPolyN Q specN.scale cpN.pUstPos cpN.pUstNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_ust
  let utt := affFromPolyN Q specN.scale cpN.pUttPos cpN.pUttNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6
    (false, 0) specN.e_utt
  checkLeafAffIntsN Q specN.M2_num specN.M2_den us ut uss ust utt

/-- Recursively verify an affine-arithmetic quadtree `CertTree` over a dyadic subbox. -/
@[expose] def checkCertTreeAff (Q : ℕ) (specN : GlideCertSpecN) (cpN : CellPolysN) :
    CertTree → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .L, ix, iy, K, K2, K6 =>
      checkLeafAffN Q specN cpN (Nat.add (Nat.mul 2 ix) 1) (Nat.add (Nat.mul 2 iy) 1) K K2 K6
  | .Q t00 t10 t01 t11, ix, iy, K, K2, K6 =>
      let K' := Nat.mul 2 K
      let K2' := Nat.mul 4 K2
      let K6' := Nat.mul 64 K6
      let ix0 := Nat.mul 2 ix
      let iy0 := Nat.mul 2 iy
      checkCertTreeAff Q specN cpN t00 ix0 iy0 K' K2' K6' &&
      checkCertTreeAff Q specN cpN t10 (Nat.add ix0 1) iy0 K' K2' K6' &&
      checkCertTreeAff Q specN cpN t01 ix0 (Nat.add iy0 1) K' K2' K6' &&
      checkCertTreeAff Q specN cpN t11 (Nat.add ix0 1) (Nat.add iy0 1) K' K2' K6'

/-- Verify a quadtree certificate for cell `(ks, k - spec.Nh)` using affine arithmetic. -/
@[expose] def checkCertCellAff (Q : ℕ) (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertTreeAff Q (toAffSpecN spec)
    (buildCellPolysNAff spec Vint (ks : ℤ) ((k : ℤ) - (spec.Nh : ℤ))) t 0 0 2 4 64

/-- Verify an entire `spec.Mh × (2 * spec.Nh)` quadtree grid using affine arithmetic. -/
@[expose] def checkCertGridAff (Q : ℕ) (spec : GlideCertSpec) (Vint : Array (Array ℤ))
    (trees : Array (Array CertTree)) : Bool :=
  (List.range spec.Mh).all fun ks =>
    let row := trees.getD ks #[]
    (List.range (2 * spec.Nh)).all fun k =>
      checkCertCellAff Q spec Vint ks k (row.getD k .L)

/-! ## Section 3: Soundness of `Aff2N` and `checkCertGridAff` -/

private theorem snToInt_neg (a : Bool × ℕ) : snToInt (snNeg a) = -snToInt a := by
  rcases a with ⟨ba, va⟩
  cases ba <;> simp only [snNeg, Bool.not_false, Bool.not_true, snToInt_false, snToInt_true,
    neg_neg]

private theorem snToInt_subNat (a b : ℕ) : snToInt (snSubNat a b) = (a : ℤ) - (b : ℤ) := by
  dsimp only [snSubNat]; split_ifs with h
  · rw [Nat.ble_eq] at h; rw [snToInt_false, Nat.sub_eq]; omega
  · rw [Nat.ble_eq, not_le] at h; rw [snToInt_true, Nat.sub_eq]; omega

private theorem snDivRem_sound (a : Bool × ℕ) {d : ℕ} (_hd : 0 < d) :
    |(snToInt a : ℝ) - (snToInt (snDivRem a d).1 : ℝ) * (d : ℝ)| =
      ((snDivRem a d).2 : ℝ) := by
  have hmod : d * (a.2 / d) + a.2 % d = a.2 := Nat.div_add_mod a.2 d
  have hmod_r : (a.2 : ℝ) - ((a.2 / d : ℕ) : ℝ) * (d : ℝ) = ((a.2 % d : ℕ) : ℝ) := by
    have hz : (d : ℝ) * ((a.2 / d : ℕ) : ℝ) + ((a.2 % d : ℕ) : ℝ) = (a.2 : ℝ) := by
      exact_mod_cast hmod
    linarith
  rcases a with ⟨ba, va⟩; cases ba
  · dsimp only [snDivRem]
    rw [snToInt_false]
    change |(va : ℝ) - ((va / d : ℕ) : ℝ) * (d : ℝ)| = ((va % d : ℕ) : ℝ)
    rw [hmod_r, abs_of_nonneg (Nat.cast_nonneg _)]
  · dsimp only [snDivRem]
    rw [snToInt_true, snToInt_true]; push_cast
    change |-(va : ℝ) - -((va / d : ℕ) : ℝ) * (d : ℝ)| = ((va % d : ℕ) : ℝ)
    rw [show -((va : ℝ)) - -((va / d : ℕ) : ℝ) * (d : ℝ) = -((va % d : ℕ) : ℝ) by linarith,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem le_snCdiv1_mul (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) ≤ (snCdiv1 a d : ℝ) * (d : ℝ) := by
  change (a : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) * (d : ℝ)
  have hnat : a ≤ ((a + d - 1) / d) * d := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.zero_le _
    · have h1 := Nat.div_add_mod' (a + d - 1) d
      have h2 := Nat.mod_lt (a + d - 1) hd
      omega
  exact_mod_cast hnat

private theorem abs_snToInt_eq (a : Bool × ℕ) : |(snToInt a : ℝ)| = (a.2 : ℝ) := by
  rcases a with ⟨ba, va⟩; cases ba
  · rw [snToInt_false]; exact abs_of_nonneg (Nat.cast_nonneg _)
  · rw [snToInt_true, Int.cast_neg, abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)

private theorem affAdd_sound {Q : ℕ} {a b : Aff2N} {x y u v : ℝ}
    (ha : Aff2Ok Q a x u v) (hb : Aff2Ok Q b y u v) :
    Aff2Ok Q (affAdd a b) (x + y) u v := by
  dsimp only [Aff2Ok, affAdd] at ha hb ⊢
  rw [snToInt_add, snToInt_add, snToInt_add, Nat.add_eq]
  push_cast
  have hid : (Q : ℝ) * (x + y) -
      (((snToInt a.c0 : ℝ) + (snToInt b.c0 : ℝ)) +
        ((snToInt a.cu : ℝ) + (snToInt b.cu : ℝ)) * u +
        ((snToInt a.cv : ℝ) + (snToInt b.cv : ℝ)) * v) =
      ((Q : ℝ) * x - ((snToInt a.c0 : ℝ) + (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v)) +
      ((Q : ℝ) * y - ((snToInt b.c0 : ℝ) + (snToInt b.cu : ℝ) * u + (snToInt b.cv : ℝ) * v)) := by
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem affSub_sound {Q : ℕ} {a b : Aff2N} {x y u v : ℝ}
    (ha : Aff2Ok Q a x u v) (hb : Aff2Ok Q b y u v) :
    Aff2Ok Q (affSub a b) (x - y) u v := by
  dsimp only [Aff2Ok, affSub] at ha hb ⊢
  rw [snToInt_add, snToInt_add, snToInt_add, snToInt_neg, snToInt_neg, snToInt_neg, Nat.add_eq]
  push_cast
  have hid : (Q : ℝ) * (x - y) -
      (((snToInt a.c0 : ℝ) + -(snToInt b.c0 : ℝ)) +
        ((snToInt a.cu : ℝ) + -(snToInt b.cu : ℝ)) * u +
        ((snToInt a.cv : ℝ) + -(snToInt b.cv : ℝ)) * v) =
      ((Q : ℝ) * x - ((snToInt a.c0 : ℝ) + (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v)) -
      ((Q : ℝ) * y - ((snToInt b.c0 : ℝ) + (snToInt b.cu : ℝ) * u + (snToInt b.cv : ℝ) * v)) := by
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add ha hb)

private theorem affScaleNat_sound {Q : ℕ} (k : ℕ) {a : Aff2N} {x u v : ℝ}
    (ha : Aff2Ok Q a x u v) :
    Aff2Ok Q (affScaleNat k a) ((k : ℝ) * x) u v := by
  dsimp only [Aff2Ok, affScaleNat] at ha ⊢
  rw [snToInt_mul, snToInt_mul, snToInt_mul, snToInt_false, Nat.mul_eq]
  push_cast
  have hid : (Q : ℝ) * ((k : ℝ) * x) -
      ((k : ℝ) * (snToInt a.c0 : ℝ) + (k : ℝ) * (snToInt a.cu : ℝ) * u +
        (k : ℝ) * (snToInt a.cv : ℝ) * v) =
      (k : ℝ) * ((Q : ℝ) * x -
        ((snToInt a.c0 : ℝ) + (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v)) := by
    ring
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)

private theorem affMul_sound {Q : ℕ} (hQ : 0 < Q) {a b : Aff2N} {x y u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ha : Aff2Ok Q a x u v) (hb : Aff2Ok Q b y u v) :
    Aff2Ok Q (affMul Q a b) (x * y) u v := by
  dsimp only [Aff2Ok] at ha hb ⊢
  set Ra := Nat.add (Nat.add a.cu.2 a.cv.2) a.rad
  set Rb := Nat.add (Nat.add b.cu.2 b.cv.2) b.rad
  set C0 := snMul a.c0 b.c0
  set Cu := snAdd (snMul a.c0 b.cu) (snMul b.c0 a.cu)
  set Cv := snAdd (snMul a.c0 b.cv) (snMul b.c0 a.cv)
  set r0 := snDivRem C0 Q
  set ru := snDivRem Cu Q
  set rv := snDivRem Cv Q
  set E := Nat.add (Nat.add (Nat.mul a.c0.2 b.rad) (Nat.mul b.c0.2 a.rad))
    (Nat.add (Nat.mul Ra Rb) (Nat.add r0.2 (Nat.add ru.2 rv.2)))
  change |(Q : ℝ) * (x * y) -
    ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v)| ≤
    (snCdiv1 E Q : ℝ)
  set δx := (Q : ℝ) * x - ((snToInt a.c0 : ℝ) + (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v)
  set δy := (Q : ℝ) * y - ((snToInt b.c0 : ℝ) + (snToInt b.cu : ℝ) * u + (snToInt b.cv : ℝ) * v)
  set Δx := (Q : ℝ) * x - (snToInt a.c0 : ℝ)
  set Δy := (Q : ℝ) * y - (snToInt b.c0 : ℝ)
  have hΔx_eq : Δx = (snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v + δx := by
    dsimp [Δx, δx]; ring
  have hΔy_eq : Δy = (snToInt b.cu : ℝ) * u + (snToInt b.cv : ℝ) * v + δy := by
    dsimp [Δy, δy]; ring
  have hΔx_le : |Δx| ≤ (Ra : ℝ) := by
    rw [hΔx_eq]
    have ha' : |δx| ≤ (a.rad : ℝ) := ha
    have h1 := (abs_add_le ((snToInt a.cu : ℝ) * u + (snToInt a.cv : ℝ) * v) δx).trans
      (add_le_add (abs_add_le ((snToInt a.cu : ℝ) * u) ((snToInt a.cv : ℝ) * v)) ha')
    have h2 : |(snToInt a.cu : ℝ) * u| ≤ (a.cu.2 : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
    have h3 : |(snToInt a.cv : ℝ) * v| ≤ (a.cv.2 : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
    dsimp [Ra]; push_cast; linarith
  have hΔy_le : |Δy| ≤ (Rb : ℝ) := by
    rw [hΔy_eq]
    have hb' : |δy| ≤ (b.rad : ℝ) := hb
    have h1 := (abs_add_le ((snToInt b.cu : ℝ) * u + (snToInt b.cv : ℝ) * v) δy).trans
      (add_le_add (abs_add_le ((snToInt b.cu : ℝ) * u) ((snToInt b.cv : ℝ) * v)) hb')
    have h2 : |(snToInt b.cu : ℝ) * u| ≤ (b.cu.2 : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
    have h3 : |(snToInt b.cv : ℝ) * v| ≤ (b.cv.2 : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
    dsimp [Rb]; push_cast; linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hC0 : (snToInt C0 : ℝ) = (snToInt a.c0 : ℝ) * (snToInt b.c0 : ℝ) := by
    dsimp [C0]; rw [snToInt_mul]; push_cast; ring
  have hCu : (snToInt Cu : ℝ) =
      (snToInt a.c0 : ℝ) * (snToInt b.cu : ℝ) + (snToInt b.c0 : ℝ) * (snToInt a.cu : ℝ) := by
    dsimp [Cu]; rw [snToInt_add, snToInt_mul, snToInt_mul]; push_cast; ring
  have hCv : (snToInt Cv : ℝ) =
      (snToInt a.c0 : ℝ) * (snToInt b.cv : ℝ) + (snToInt b.c0 : ℝ) * (snToInt a.cv : ℝ) := by
    dsimp [Cv]; rw [snToInt_add, snToInt_mul, snToInt_mul]; push_cast; ring
  have hid : (Q : ℝ) * ((Q : ℝ) * (x * y) -
      ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v)) =
      ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (Q : ℝ)) +
      ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u +
      ((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (Q : ℝ)) * v +
      ((snToInt a.c0 : ℝ) * δy + (snToInt b.c0 : ℝ) * δx + Δx * Δy) := by
    rw [hC0, hCu, hCv]
    have hx : (Q : ℝ) * x = (snToInt a.c0 : ℝ) + Δx := by dsimp [Δx]; ring
    have hy : (Q : ℝ) * y = (snToInt b.c0 : ℝ) + Δy := by dsimp [Δy]; ring
    calc (Q : ℝ) * ((Q : ℝ) * (x * y) -
          ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v))
        = ((Q : ℝ) * x) * ((Q : ℝ) * y) -
            (Q : ℝ) * ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v) := by
          ring
      _ = (((snToInt a.c0 : ℝ) + Δx) * ((snToInt b.c0 : ℝ) + Δy)) -
            (Q : ℝ) * ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v) := by
          rw [hx, hy]
      _ = _ := by
          dsimp only [Δx, δx, Δy, δy]; ring
  have hmul_le : (Q : ℝ) * |(Q : ℝ) * (x * y) -
      ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v)| ≤
      (snCdiv1 E Q : ℝ) * (Q : ℝ) := by
    rw [← abs_of_pos hQ_pos, ← abs_mul, abs_of_pos hQ_pos, hid]
    have e0 := snDivRem_sound C0 hQ
    have eu := snDivRem_sound Cu hQ
    have ev := snDivRem_sound Cv hQ
    have hm_u : |((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u| ≤ (ru.2 : ℝ) := by
      rw [abs_mul, eu]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
    have hm_v : |((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (Q : ℝ)) * v| ≤ (rv.2 : ℝ) := by
      rw [abs_mul, ev]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
    have hm_ax : |(snToInt a.c0 : ℝ) * δy| ≤ (a.c0.2 : ℝ) * (b.rad : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    have hm_by : |(snToInt b.c0 : ℝ) * δx| ≤ (b.c0.2 : ℝ) * (a.rad : ℝ) := by
      rw [abs_mul, abs_snToInt_eq]; exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    have hm_dd : |Δx * Δy| ≤ (Ra : ℝ) * (Rb : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hΔx_le hΔy_le (abs_nonneg _) (Nat.cast_nonneg _)
    have hE_le : |((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (Q : ℝ)) +
        ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u +
        ((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (Q : ℝ)) * v +
        ((snToInt a.c0 : ℝ) * δy + (snToInt b.c0 : ℝ) * δx + Δx * Δy)| ≤ (E : ℝ) := by
      have hsum := abs_add_le
        (((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (Q : ℝ)) +
          ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u +
          ((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (Q : ℝ)) * v)
        ((snToInt a.c0 : ℝ) * δy + (snToInt b.c0 : ℝ) * δx + Δx * Δy)
      have ha1 := abs_add_le
        (((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (Q : ℝ)) +
          ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u)
        (((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (Q : ℝ)) * v)
      have ha2 := abs_add_le
        ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (Q : ℝ))
        (((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (Q : ℝ)) * u)
      have hb1 := abs_add_le ((snToInt a.c0 : ℝ) * δy + (snToInt b.c0 : ℝ) * δx) (Δx * Δy)
      have hb2 := abs_add_le ((snToInt a.c0 : ℝ) * δy) ((snToInt b.c0 : ℝ) * δx)
      dsimp [E]; push_cast
      linarith [e0, hm_u, hm_v, hm_ax, hm_by, hm_dd]
    exact hE_le.trans (le_snCdiv1_mul E hQ)
  rw [mul_comm (Q : ℝ)] at hmul_le
  exact le_of_mul_le_mul_right hmul_le hQ_pos

private theorem affNonneg_sound {Q : ℕ} (hQ : 0 < Q) {a : Aff2N} {x u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ha : Aff2Ok Q a x u v) (hok : affNonneg a = true) :
    0 ≤ x := by
  dsimp only [affNonneg] at hok
  rw [snLe_iff, snToInt_false] at hok
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hle : ((a.cu.2 + a.cv.2 + a.rad : ℕ) : ℝ) ≤ (snToInt a.c0 : ℝ) := by
    have h1 : ((Nat.add (Nat.add a.cu.2 a.cv.2) a.rad : ℕ) : ℤ) ≤ snToInt a.c0 := hok
    simp only [Nat.add_eq] at h1
    exact_mod_cast h1
  have h1 := (abs_le.mp ha).1
  have h2 : |(snToInt a.cu : ℝ) * u| ≤ (a.cu.2 : ℝ) := by
    rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
  have h3 : |(snToInt a.cv : ℝ) * v| ≤ (a.cv.2 : ℝ) := by
    rw [abs_mul, abs_snToInt_eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
  have hQx : 0 ≤ (Q : ℝ) * x := by
    push_cast at hle
    linarith [(abs_le.mp h2).1, (abs_le.mp h3).1]
  exact nonneg_of_mul_nonneg_right hQx hQ_pos

private theorem abs_evalPoly33_sub_lin_le (qP qN : Poly33N) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    let q := poly33NToPoly33 qP qN
    let rem : ℕ :=
      Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r0.c2 qN.r0.c2) (natDiffAbs qP.r0.c3 qN.r0.c3))
          (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2)))
        (Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0))
            (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2)))
          (Nat.add
            (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0))
            (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1)
              (Nat.add (natDiffAbs qP.r3.c2 qN.r3.c2) (natDiffAbs qP.r3.c3 qN.r3.c3)))))
    |evalPoly33 q u v -
      ((q.r0.c0 : ℝ) + (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)| ≤ (rem : ℝ) := by
  intro q rem
  have hpow_le : ∀ (z : ℝ) (k : ℕ), |z| ≤ 1 → |z ^ k| ≤ 1 := by
    intro z k hz; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg z) hz
  have hterm : ∀ (a b : ℕ) (i j : ℕ),
      |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * u ^ i * v ^ j| ≤ (natDiffAbs a b : ℝ) := by
    intro a b i j
    rw [abs_mul, abs_mul]
    have hab : |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| = (natDiffAbs a b : ℝ) := by
      have heq := natDiffAbs_eq a b
      exact_mod_cast heq.symm
    calc |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| * |u ^ i| * |v ^ j|
        ≤ (natDiffAbs a b : ℝ) * 1 * 1 := by
          rw [hab]
          gcongr
          · exact hpow_le u i hu
          · exact hpow_le v j hv
      _ = (natDiffAbs a b : ℝ) := by ring
  have hid : evalPoly33 q u v -
      ((q.r0.c0 : ℝ) + (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v) =
      ((((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 2 +
       (((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 3 +
       (((qP.r1.c1 : ℤ) - (qN.r1.c1 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 1 +
       (((qP.r1.c2 : ℤ) - (qN.r1.c2 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 2) +
      ((((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 3 +
       (((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 0 +
       (((qP.r2.c1 : ℤ) - (qN.r2.c1 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 1 +
       (((qP.r2.c2 : ℤ) - (qN.r2.c2 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 2) +
      ((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3 +
       (((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0 +
       (((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 1 +
       (((qP.r3.c2 : ℤ) - (qN.r3.c2 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 2 +
       (((qP.r3.c3 : ℤ) - (qN.r3.c3 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 3) := by
    change (((((qP.r0.c0 : ℤ) - (qN.r0.c0 : ℤ) : ℤ) : ℝ) +
        (((qP.r0.c1 : ℤ) - (qN.r0.c1 : ℤ) : ℤ) : ℝ) * v +
        (((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * v ^ 2 +
        (((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * v ^ 3) +
      ((((qP.r1.c0 : ℤ) - (qN.r1.c0 : ℤ) : ℤ) : ℝ) +
        (((qP.r1.c1 : ℤ) - (qN.r1.c1 : ℤ) : ℤ) : ℝ) * v +
        (((qP.r1.c2 : ℤ) - (qN.r1.c2 : ℤ) : ℤ) : ℝ) * v ^ 2 +
        (((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * v ^ 3) * u +
      ((((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) +
        (((qP.r2.c1 : ℤ) - (qN.r2.c1 : ℤ) : ℤ) : ℝ) * v +
        (((qP.r2.c2 : ℤ) - (qN.r2.c2 : ℤ) : ℤ) : ℝ) * v ^ 2 +
        (((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * v ^ 3) * u ^ 2 +
      ((((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) +
        (((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * v +
        (((qP.r3.c2 : ℤ) - (qN.r3.c2 : ℤ) : ℤ) : ℝ) * v ^ 2 +
        (((qP.r3.c3 : ℤ) - (qN.r3.c3 : ℤ) : ℤ) : ℝ) * v ^ 3) * u ^ 3) -
      ((((qP.r0.c0 : ℤ) - (qN.r0.c0 : ℤ) : ℤ) : ℝ) +
        (((qP.r1.c0 : ℤ) - (qN.r1.c0 : ℤ) : ℤ) : ℝ) * u +
        (((qP.r0.c1 : ℤ) - (qN.r0.c1 : ℤ) : ℤ) : ℝ) * v) = _
    push_cast; ring
  rw [hid]
  have h1 := hterm qP.r0.c2 qN.r0.c2 0 2
  have h2 := hterm qP.r0.c3 qN.r0.c3 0 3
  have h3 := hterm qP.r1.c1 qN.r1.c1 1 1
  have h4 := hterm qP.r1.c2 qN.r1.c2 1 2
  have h5 := hterm qP.r1.c3 qN.r1.c3 1 3
  have h6 := hterm qP.r2.c0 qN.r2.c0 2 0
  have h7 := hterm qP.r2.c1 qN.r2.c1 2 1
  have h8 := hterm qP.r2.c2 qN.r2.c2 2 2
  have h9 := hterm qP.r2.c3 qN.r2.c3 2 3
  have h10 := hterm qP.r3.c0 qN.r3.c0 3 0
  have h11 := hterm qP.r3.c1 qN.r3.c1 3 1
  have h12 := hterm qP.r3.c2 qN.r3.c2 3 2
  have h13 := hterm qP.r3.c3 qN.r3.c3 3 3
  have b1 : |((((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 2 +
      (((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 3 +
      (((qP.r1.c1 : ℤ) - (qN.r1.c1 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 1 +
      (((qP.r1.c2 : ℤ) - (qN.r1.c2 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 2)| ≤
      (natDiffAbs qP.r0.c2 qN.r0.c2 : ℝ) + (natDiffAbs qP.r0.c3 qN.r0.c3 : ℝ) +
      (natDiffAbs qP.r1.c1 qN.r1.c1 : ℝ) + (natDiffAbs qP.r1.c2 qN.r1.c2 : ℝ) := by
    have a1 := abs_add_le
      ((((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 2 +
       (((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 3 +
       (((qP.r1.c1 : ℤ) - (qN.r1.c1 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 1)
      ((((qP.r1.c2 : ℤ) - (qN.r1.c2 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 2)
    have a2 := abs_add_le
      ((((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 2 +
       (((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 3)
      ((((qP.r1.c1 : ℤ) - (qN.r1.c1 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 1)
    have a3 := abs_add_le
      ((((qP.r0.c2 : ℤ) - (qN.r0.c2 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 2)
      ((((qP.r0.c3 : ℤ) - (qN.r0.c3 : ℤ) : ℤ) : ℝ) * u ^ 0 * v ^ 3)
    linarith
  have b2 : |((((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 3 +
      (((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 0 +
      (((qP.r2.c1 : ℤ) - (qN.r2.c1 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 1 +
      (((qP.r2.c2 : ℤ) - (qN.r2.c2 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 2)| ≤
      (natDiffAbs qP.r1.c3 qN.r1.c3 : ℝ) + (natDiffAbs qP.r2.c0 qN.r2.c0 : ℝ) +
      (natDiffAbs qP.r2.c1 qN.r2.c1 : ℝ) + (natDiffAbs qP.r2.c2 qN.r2.c2 : ℝ) := by
    have a1 := abs_add_le
      ((((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 3 +
       (((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 0 +
       (((qP.r2.c1 : ℤ) - (qN.r2.c1 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 1)
      ((((qP.r2.c2 : ℤ) - (qN.r2.c2 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 2)
    have a2 := abs_add_le
      ((((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 3 +
       (((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 0)
      ((((qP.r2.c1 : ℤ) - (qN.r2.c1 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 1)
    have a3 := abs_add_le
      ((((qP.r1.c3 : ℤ) - (qN.r1.c3 : ℤ) : ℤ) : ℝ) * u ^ 1 * v ^ 3)
      ((((qP.r2.c0 : ℤ) - (qN.r2.c0 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 0)
    linarith
  have b3 : |((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3 +
      (((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0 +
      (((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 1 +
      (((qP.r3.c2 : ℤ) - (qN.r3.c2 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 2 +
      (((qP.r3.c3 : ℤ) - (qN.r3.c3 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 3)| ≤
      (natDiffAbs qP.r2.c3 qN.r2.c3 : ℝ) + (natDiffAbs qP.r3.c0 qN.r3.c0 : ℝ) +
      (natDiffAbs qP.r3.c1 qN.r3.c1 : ℝ) + (natDiffAbs qP.r3.c2 qN.r3.c2 : ℝ) +
      (natDiffAbs qP.r3.c3 qN.r3.c3 : ℝ) := by
    have a1 := abs_add_le
      ((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3 +
       (((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0 +
       (((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 1 +
       (((qP.r3.c2 : ℤ) - (qN.r3.c2 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 2)
      ((((qP.r3.c3 : ℤ) - (qN.r3.c3 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 3)
    have a2 := abs_add_le
      ((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3 +
       (((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0 +
       (((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 1)
      ((((qP.r3.c2 : ℤ) - (qN.r3.c2 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 2)
    have a3 := abs_add_le
      ((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3 +
       (((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0)
      ((((qP.r3.c1 : ℤ) - (qN.r3.c1 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 1)
    have a4 := abs_add_le
      ((((qP.r2.c3 : ℤ) - (qN.r2.c3 : ℤ) : ℤ) : ℝ) * u ^ 2 * v ^ 3)
      ((((qP.r3.c0 : ℤ) - (qN.r3.c0 : ℤ) : ℤ) : ℝ) * u ^ 3 * v ^ 0)
    linarith
  have hall := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
  dsimp only [rem]; simp only [Nat.add_eq]; push_cast at hall ⊢; linarith

private theorem affFromPolyN_sound {Q scale : ℕ} (_hQ : 0 < Q) (hscale : 0 < scale)
    {p : Poly33} {pPos pNeg : Poly33N} (hp : poly33NToPoly33 pPos pNeg = p)
    {ix iy K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6 : ℕ}
    (hK : 0 < K) (hK2 : K2 = K * K) (hK3 : K3 = K2 * K) (hK6 : K6 = K * K * K * K * K * K)
    (h2x : two_xc = 2 * (2 * ix + 1)) (h3x : three_xc = 3 * (2 * ix + 1))
    (h3x2 : three_xc2 = 3 * (2 * ix + 1) * (2 * ix + 1))
    (h2y : two_yc = 2 * (2 * iy + 1)) (h3y : three_yc = 3 * (2 * iy + 1))
    (h3y2 : three_yc2 = 3 * (2 * iy + 1) * (2 * iy + 1))
    {ξ η val u v : ℝ} {sh : Bool × ℕ} {err : ℕ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hξ : ξ = ((2 * ix + 1 : ℕ) + u) / (K : ℝ))
    (hη : η = ((2 * iy + 1 : ℕ) + v) / (K : ℝ))
    (habs : |(scale : ℝ) * val - (evalPoly33 p ξ η + (snToInt sh : ℝ))| ≤ (err : ℝ)) :
    Aff2Ok Q (affFromPolyN Q scale pPos pNeg
      (2 * ix + 1) (2 * iy + 1) K K2 K3 two_xc three_xc three_xc2
      two_yc three_yc three_yc2 K6 sh err) val u v := by
  dsimp only [affFromPolyN, Aff2Ok]
  set qP := shiftPoly33N pPos
    (2 * ix + 1) (2 * iy + 1) K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  set qN := shiftPoly33N pNeg
    (2 * ix + 1) (2 * iy + 1) K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  have hshift : poly33NToPoly33 qP qN =
      shiftPoly33 p ((2 * ix + 1 : ℕ) : ℤ) ((2 * iy + 1 : ℕ) : ℤ) (K : ℤ) := by
    rw [← hp]
    exact shiftPoly33N_eq pPos pNeg
      (2 * ix + 1) (2 * iy + 1) K K2 K3 two_xc three_xc three_xc2
      two_yc three_yc three_yc2 hK2 hK3 h2x h3x h3x2 h2y h3y h3y2
  have hK_ne : ((K : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hpoly_eq : (K6 : ℝ) * evalPoly33 p ξ η = evalPoly33 (poly33NToPoly33 qP qN) u v := by
    rw [hshift, evalPoly33_shiftPoly33 p ((2 * ix + 1 : ℕ) : ℤ) ((2 * iy + 1 : ℕ) : ℤ) hK_ne u v,
      hK6]
    have hK6_cast : ((K * K * K * K * K * K : ℕ) : ℝ) = ((K : ℤ) : ℝ) ^ 6 := by push_cast; ring
    rw [hK6_cast, hξ, hη]; push_cast; rfl
  have hlin_err := abs_evalPoly33_sub_lin_le qP qN hu hv
  dsimp only at hlin_err
  set rem := Nat.add
    (Nat.add (Nat.add (natDiffAbs qP.r0.c2 qN.r0.c2) (natDiffAbs qP.r0.c3 qN.r0.c3))
      (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2)))
    (Nat.add
      (Nat.add (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0))
        (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2)))
      (Nat.add
        (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0))
        (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1)
          (Nat.add (natDiffAbs qP.r3.c2 qN.r3.c2) (natDiffAbs qP.r3.c3 qN.r3.c3)))))
  set q := poly33NToPoly33 qP qN
  have hK6_pos : 0 < K6 := by rw [hK6]; positivity
  have hD_pos : 0 < Nat.mul scale K6 := Nat.mul_pos hscale hK6_pos
  have hD_pos_r : (0 : ℝ) < ((Nat.mul scale K6 : ℕ) : ℝ) := by exact_mod_cast hD_pos
  have hD_cast : ((Nat.mul scale K6 : ℕ) : ℝ) = (scale : ℝ) * (K6 : ℝ) := by
    rw [Nat.mul_eq]; push_cast; ring
  have hmul_k6 : |(K6 : ℝ) * (scale : ℝ) * val -
      ((K6 : ℝ) * evalPoly33 p ξ η + (K6 : ℝ) * (snToInt sh : ℝ))| ≤
      (K6 : ℝ) * (err : ℝ) := by
    have heq : (K6 : ℝ) * (scale : ℝ) * val -
        ((K6 : ℝ) * evalPoly33 p ξ η + (K6 : ℝ) * (snToInt sh : ℝ)) =
        (K6 : ℝ) * ((scale : ℝ) * val - (evalPoly33 p ξ η + (snToInt sh : ℝ))) := by ring
    rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg K6)]
    exact mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg K6)
  rw [hpoly_eq] at hmul_k6
  have hD_val : |(K6 : ℝ) * (scale : ℝ) * val -
      (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
        (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)| ≤
      (rem : ℝ) + (K6 : ℝ) * (err : ℝ) := by
    have hid : (K6 : ℝ) * (scale : ℝ) * val -
        (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
          (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v) =
        ((K6 : ℝ) * (scale : ℝ) * val -
          (evalPoly33 q u v + (K6 : ℝ) * (snToInt sh : ℝ))) +
        (evalPoly33 q u v -
          ((q.r0.c0 : ℝ) + (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)) := by ring
    rw [hid]
    have hadd := add_le_add hmul_k6 hlin_err
    rw [add_comm ((K6 : ℝ) * (err : ℝ)) (rem : ℝ)] at hadd
    exact (abs_add_le _ _).trans hadd
  set q00 := snSubNat qP.r0.c0 qN.r0.c0
  set q10 := snSubNat qP.r1.c0 qN.r1.c0
  set q01 := snSubNat qP.r0.c1 qN.r0.c1
  set C0 := snMul (false, Q) (snAdd q00 (snMul (false, K6) sh))
  set Cu := snMul (false, Q) q10
  set Cv := snMul (false, Q) q01
  set D := Nat.mul scale K6
  set r0 := snDivRem C0 D
  set ru := snDivRem Cu D
  set rv := snDivRem Cv D
  set E := Nat.add (Nat.mul Q (Nat.add rem (Nat.mul K6 err)))
    (Nat.add r0.2 (Nat.add ru.2 rv.2))
  have hq00 : (snToInt q00 : ℝ) = (q.r0.c0 : ℝ) := by
    rw [show q00 = snSubNat qP.r0.c0 qN.r0.c0 from rfl, snToInt_subNat]; rfl
  have hq10 : (snToInt q10 : ℝ) = (q.r1.c0 : ℝ) := by
    rw [show q10 = snSubNat qP.r1.c0 qN.r1.c0 from rfl, snToInt_subNat]; rfl
  have hq01 : (snToInt q01 : ℝ) = (q.r0.c1 : ℝ) := by
    rw [show q01 = snSubNat qP.r0.c1 qN.r0.c1 from rfl, snToInt_subNat]; rfl
  have hC0 : (snToInt C0 : ℝ) = (Q : ℝ) * ((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) := by
    dsimp [C0]; rw [snToInt_mul, snToInt_add, snToInt_mul, snToInt_false, snToInt_false]
    push_cast; rw [hq00]
  have hCu : (snToInt Cu : ℝ) = (Q : ℝ) * (q.r1.c0 : ℝ) := by
    dsimp [Cu]; rw [snToInt_mul, snToInt_false]; push_cast; rw [hq10]
  have hCv : (snToInt Cv : ℝ) = (Q : ℝ) * (q.r0.c1 : ℝ) := by
    dsimp [Cv]; rw [snToInt_mul, snToInt_false]; push_cast; rw [hq01]
  have hQD : (D : ℝ) * ((Q : ℝ) * val -
      ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v)) =
      (Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
        (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
          (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)) +
      ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (D : ℝ)) +
      ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (D : ℝ)) * u +
      ((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (D : ℝ)) * v := by
    rw [hC0, hCu, hCv, hD_cast]; ring
  have hmul_D : |(D : ℝ) * ((Q : ℝ) * val -
      ((snToInt r0.1 : ℝ) + (snToInt ru.1 : ℝ) * u + (snToInt rv.1 : ℝ) * v))| ≤
      (snCdiv1 E D : ℝ) * (D : ℝ) := by
    rw [hQD]
    have e0 := snDivRem_sound C0 hD_pos
    have eu := snDivRem_sound Cu hD_pos
    have ev := snDivRem_sound Cv hD_pos
    have hm_u : |((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (D : ℝ)) * u| ≤ (ru.2 : ℝ) := by
      rw [abs_mul, eu]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
    have hm_v : |((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (D : ℝ)) * v| ≤ (rv.2 : ℝ) := by
      rw [abs_mul, ev]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
    have hm_q : |(Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
        (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
          (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v))| ≤
        (Q : ℝ) * ((rem : ℝ) + (K6 : ℝ) * (err : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
      exact mul_le_mul_of_nonneg_left hD_val (Nat.cast_nonneg Q)
    have hE_le : |((Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
        (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
          (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)) +
        ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (D : ℝ))) +
        ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (D : ℝ)) * u +
        ((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (D : ℝ)) * v| ≤ (E : ℝ) := by
      have ha1 := abs_add_le
        (((Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
          (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
            (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)) +
          ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (D : ℝ))) +
          ((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (D : ℝ)) * u)
        (((snToInt Cv : ℝ) - (snToInt rv.1 : ℝ) * (D : ℝ)) * v)
      have ha2 := abs_add_le
        ((Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
          (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
            (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)) +
          ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (D : ℝ)))
        (((snToInt Cu : ℝ) - (snToInt ru.1 : ℝ) * (D : ℝ)) * u)
      have ha3 := abs_add_le
        ((Q : ℝ) * ((K6 : ℝ) * (scale : ℝ) * val -
          (((q.r0.c0 : ℝ) + (K6 : ℝ) * (snToInt sh : ℝ)) +
            (q.r1.c0 : ℝ) * u + (q.r0.c1 : ℝ) * v)))
        ((snToInt C0 : ℝ) - (snToInt r0.1 : ℝ) * (D : ℝ))
      dsimp [E]; push_cast
      linarith [e0, hm_q, hm_u, hm_v]
    exact hE_le.trans (le_snCdiv1_mul E hD_pos)
  rw [abs_mul, abs_of_pos hD_pos_r, mul_comm (D : ℝ)] at hmul_D
  exact le_of_mul_le_mul_right hmul_D hD_pos_r

private theorem cellPolysAff_sound (spec : GlideCertSpec)
    (hM : 0 < spec.Mh) (hDg : 0 < spec.D_geom)
    (hverr : 0 ≤ spec.v_err)
    {hs ht c_drift B : ℝ}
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
    let cp := buildCellPolysAff spec Vint ks lt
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
  have eval_cell (k_coeff : ℤ) (rx ry : Fin 4 → Row4) :
      evalPoly33 (cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt k_coeff rx ry) ξ η =
        ∑ ip : Fin 4, ∑ jq : Fin 4,
          (cI (ks - 1 + (ip.1 : ℤ)) (lt - 1 + (jq.1 : ℤ)) : ℝ) * (k_coeff : ℝ) *
            evalRow4 (rx ip) ξ * evalRow4 (ry jq) η := by
    dsimp only [cellPolySum, cellRowTerm, cI]
    simp only [evalPoly33_add, evalPoly33_tensor, Int.cast_mul, Fin.sum_univ_four]
    have h0 : ((0 : Fin 4).1 : ℤ) = 0 := rfl
    have h1 : ((1 : Fin 4).1 : ℤ) = 1 := rfl
    have h2 : ((2 : Fin 4).1 : ℤ) = 2 := rfl
    have h3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
    rw [h0, h1, h2, h3]
    simp only [add_zero, show ∀ x : ℤ, x - 1 + 1 = x by intro x; ring,
      show ∀ x : ℤ, x - 1 + 2 = x + 1 by intro x; ring,
      show ∀ x : ℤ, x - 1 + 3 = x + 2 by intro x; ring]
    ring
  have sum_cell (φ ψ : ℝ → ℝ) (hφ : ∀ z, 2 ≤ |z| → φ z = 0) (hψ : ∀ z, 2 ≤ |z| → ψ z = 0)
      (P Q : Fin 4 → Row4) (hP : ∀ ip : Fin 4, 6 * φ (ξ + 1 - (ip.1 : ℝ)) = evalRow4 (P ip) ξ)
      (hQ : ∀ jq : Fin 4, 6 * ψ (η + 1 - (jq.1 : ℝ)) = evalRow4 (Q jq) η)
      (k_coeff : ℤ) (coeff_real : ℝ) (hk : (k_coeff : ℝ) / (spec.D_geom : ℝ) = coeff_real)
      (S_P S_Q : ℝ) (hSP : ∑ ip : Fin 4, |evalRow4 (P ip) ξ| ≤ S_P)
      (hSQ : ∑ jq : Fin 4, |evalRow4 (Q jq) η| ≤ S_Q) :
      |scale * coeff_real * splineSum2D cR φ ψ (s / hs) (t / ht) -
        evalPoly33 (cellPolySum spec.Mh N0 spec.Bht_int Vint ks lt k_coeff P Q) ξ η| ≤
        |(k_coeff : ℝ)| * (spec.v_err : ℝ) * (S_P * S_Q) := by
    rw [eval_cell k_coeff P Q]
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
      simp_rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun jq _ => ?_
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
          rw [abs_mul, abs_mul, abs_mul]; gcongr; exact hc_err _ _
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
    have htri_le := (abs_add_le _ _).trans (add_le_add h1 hcd)
    refine htri_le.trans_eq ?_; push_cast; ring
  · rw [glideUt_def, ← mul_assoc]; refine h2.trans_eq ?_; push_cast; ring
  · rw [glideUss_def, ← mul_assoc]; refine h3.trans_eq ?_; push_cast; ring
  · rw [glideUst_def, ← mul_assoc]; refine h4.trans_eq ?_; push_cast; ring
  · rw [glideUtt_def, ← mul_assoc]; refine h5.trans_eq ?_; push_cast; ring

private theorem checkLeafAffIntsN_sound {Q M2_num M2_den : ℕ} (hQ : 0 < Q) (hM2d : 0 < M2_den)
    {us ut uss ust utt : Aff2N} {us_r ut_r uss_r ust_r utt_r u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hus : Aff2Ok Q us us_r u v) (hut : Aff2Ok Q ut ut_r u v)
    (huss : Aff2Ok Q uss uss_r u v) (hust : Aff2Ok Q ust ust_r u v)
    (hutt : Aff2Ok Q utt utt_r u v)
    (hok : checkLeafAffIntsN Q M2_num M2_den us ut uss ust utt = true) (vx vy : ℝ) :
    ((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
      ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2 ≤
      ((M2_num : ℝ) / (M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) * (vx ^ 2 + vy ^ 2) := by
  dsimp only [checkLeafAffIntsN] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hP, hQ_ok⟩, hDet⟩
  set a := uss_r + us_r ^ 2
  set b := ust_r + us_r * ut_r
  set c := utt_r + ut_r ^ 2
  set R2 := ((M2_num : ℝ) / (M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2)
  have a_us2 := affMul_sound hQ hu hv hus hus
  have a_ut2 := affMul_sound hQ hu hv hut hut
  have a_a11 := affAdd_sound huss a_us2
  have a_a12 := affAdd_sound hust (affMul_sound hQ hu hv hus hut)
  have a_a22 := affAdd_sound hutt a_ut2
  have a_gn2 := affAdd_sound a_us2 a_ut2
  have a_R2D := affScaleNat_sound M2_num a_gn2
  have a_a11_2 := affMul_sound hQ hu hv a_a11 a_a11
  have a_a12_2 := affMul_sound hQ hu hv a_a12 a_a12
  have a_a22_2 := affMul_sound hQ hu hv a_a22 a_a22
  have a_PD := affSub_sound a_R2D (affScaleNat_sound M2_den (affAdd_sound a_a11_2 a_a12_2))
  have a_QD := affSub_sound a_R2D (affScaleNat_sound M2_den (affAdd_sound a_a12_2 a_a22_2))
  have a_KD := affScaleNat_sound M2_den (affMul_sound hQ hu hv a_a12 (affAdd_sound a_a11 a_a22))
  have a_DetD := affSub_sound (affMul_sound hQ hu hv a_PD a_QD) (affMul_sound hQ hu hv a_KD a_KD)
  have hM2d_r : (0 : ℝ) < (M2_den : ℝ) := by exact_mod_cast hM2d
  have hP_D_nn := affNonneg_sound hQ hu hv a_PD hP
  have hQ_D_nn := affNonneg_sound hQ hu hv a_QD hQ_ok
  have hDet_D_nn := affNonneg_sound hQ hu hv a_DetD hDet
  have hP_eq : (M2_num : ℝ) * (us_r * us_r + ut_r * ut_r) -
      (M2_den : ℝ) * ((uss_r + us_r * us_r) * (uss_r + us_r * us_r) +
        (ust_r + us_r * ut_r) * (ust_r + us_r * ut_r)) =
      (M2_den : ℝ) * (R2 - (a ^ 2 + b ^ 2)) := by
    dsimp [R2, a, b]; field_simp [hM2d_r.ne']
  have hQ_eq : (M2_num : ℝ) * (us_r * us_r + ut_r * ut_r) -
      (M2_den : ℝ) * ((ust_r + us_r * ut_r) * (ust_r + us_r * ut_r) +
        (utt_r + ut_r * ut_r) * (utt_r + ut_r * ut_r)) =
      (M2_den : ℝ) * (R2 - (b ^ 2 + c ^ 2)) := by
    dsimp [R2, b, c]; field_simp [hM2d_r.ne']
  have hDet_eq : ((M2_num : ℝ) * (us_r * us_r + ut_r * ut_r) -
        (M2_den : ℝ) * ((uss_r + us_r * us_r) * (uss_r + us_r * us_r) +
          (ust_r + us_r * ut_r) * (ust_r + us_r * ut_r))) *
      ((M2_num : ℝ) * (us_r * us_r + ut_r * ut_r) -
        (M2_den : ℝ) * ((ust_r + us_r * ut_r) * (ust_r + us_r * ut_r) +
          (utt_r + ut_r * ut_r) * (utt_r + ut_r * ut_r))) -
      ((M2_den : ℝ) * ((ust_r + us_r * ut_r) *
        ((uss_r + us_r * us_r) + (utt_r + ut_r * ut_r)))) *
      ((M2_den : ℝ) * ((ust_r + us_r * ut_r) *
        ((uss_r + us_r * us_r) + (utt_r + ut_r * ut_r)))) =
      (M2_den : ℝ) ^ 2 *
        ((R2 - (a ^ 2 + b ^ 2)) * (R2 - (b ^ 2 + c ^ 2)) - (b * (a + c)) ^ 2) := by
    rw [hP_eq, hQ_eq]; dsimp [a, b, c]; ring
  have hP_nn : 0 ≤ R2 - (a ^ 2 + b ^ 2) :=
    nonneg_of_mul_nonneg_right (hP_eq ▸ hP_D_nn) hM2d_r
  have hQ_nn : 0 ≤ R2 - (b ^ 2 + c ^ 2) :=
    nonneg_of_mul_nonneg_right (hQ_eq ▸ hQ_D_nn) hM2d_r
  have hDet_nn : 0 ≤ (R2 - (a ^ 2 + b ^ 2)) * (R2 - (b ^ 2 + c ^ 2)) - (b * (a + c)) ^ 2 :=
    nonneg_of_mul_nonneg_right (hDet_eq ▸ hDet_D_nn) (sq_pos_of_pos hM2d_r)
  exact matrix2_opNorm_sq_le (x := vx) (y := vy) hP_nn hQ_nn (sub_nonneg.mp hDet_nn)

private theorem checkLeafAffN_sound (Q : ℕ) (hQ : 0 < Q) (spec : GlideCertSpec)
    (hSV : 0 < spec.S_V) (hDg : 0 < spec.D_geom) (hM2den : 0 < spec.M2_den)
    (hM2num : 0 ≤ spec.M2_num) (hverr : 0 ≤ spec.v_err) (hcderr : 0 ≤ spec.cd_err)
    (cp : CellPolys) (cpN : CellPolysN)
    (hcp : poly33NToPoly33 cpN.pUsPos cpN.pUsNeg = cp.pUs ∧
      poly33NToPoly33 cpN.pUtPos cpN.pUtNeg = cp.pUt ∧
      poly33NToPoly33 cpN.pUssPos cpN.pUssNeg = cp.pUss ∧
      poly33NToPoly33 cpN.pUstPos cpN.pUstNeg = cp.pUst ∧
      poly33NToPoly33 cpN.pUttPos cpN.pUttNeg = cp.pUtt)
    {ix iy K K2 K6 : ℕ} (hK : 0 < K) (hK2 : K2 = K * K) (hK6 : K6 = K * K * K * K * K * K)
    (hok : checkLeafAffN Q (toAffSpecN spec) cpN (2 * ix + 1) (2 * iy + 1) K K2 K6 = true)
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
  dsimp only [checkLeafAffN] at hok
  set specN := toAffSpecN spec
  have hscN_pos : 0 < specN.scale := by
    dsimp [specN, toAffSpecN]
    have h1 : 0 < spec.D_geom.toNat := Int.lt_toNat.mpr (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by decide) hSV) h1
  have hM2d_pos : 0 < specN.M2_den := by
    dsimp [specN, toAffSpecN]; exact Int.lt_toNat.mpr (by omega)
  have hM2n_cast : (specN.M2_num : ℝ) = (spec.M2_num : ℝ) := by
    dsimp [specN, toAffSpecN]; exact_mod_cast Int.toNat_of_nonneg hM2num
  have hM2d_cast : (specN.M2_den : ℝ) = (spec.M2_den : ℝ) := by
    dsimp [specN, toAffSpecN]; exact_mod_cast Int.toNat_of_nonneg hM2den.le
  have hscN_cast : (specN.scale : ℝ) = 36 * (spec.S_V : ℝ) * (spec.D_geom : ℝ) := by
    dsimp [specN, toAffSpecN]
    simp only [Nat.cast_mul]
    have hDg_cast : ((spec.D_geom.toNat : ℕ) : ℝ) = (spec.D_geom : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hDg.le
    rw [hDg_cast]; push_cast; ring
  have hcd_eq : (snToInt specN.cd_int : ℝ) = (spec.cd_int : ℝ) := by
    dsimp [specN, toAffSpecN]; exact_mod_cast snToInt_ofInt spec.cd_int
  have heus : (specN.e_us : ℝ) = ((|spec.k_s| * 72 * spec.v_err + spec.cd_err : ℤ) : ℝ) := by
    dsimp [specN, toAffSpecN]
    have hnn : 0 ≤ |spec.k_s| * 72 * spec.v_err + spec.cd_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heut : (specN.e_ut : ℝ) = ((|spec.k_t| * 72 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toAffSpecN]
    have hnn : 0 ≤ |spec.k_t| * 72 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heuss : (specN.e_uss : ℝ) = ((|spec.k_ss| * 180 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toAffSpecN]
    have hnn : 0 ≤ |spec.k_ss| * 180 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heust : (specN.e_ust : ℝ) = ((|spec.k_st| * 144 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toAffSpecN]
    have hnn : 0 ≤ |spec.k_st| * 144 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have heutt : (specN.e_utt : ℝ) = ((|spec.k_tt| * 180 * spec.v_err : ℤ) : ℝ) := by
    dsimp [specN, toAffSpecN]
    have hnn : 0 ≤ |spec.k_tt| * 180 * spec.v_err := by positivity
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hsh0 : (snToInt (false, (0 : ℕ)) : ℝ) = 0 := by rw [snToInt_false]; norm_num
  set u : ℝ := (K : ℝ) * ξ - ((2 * ix + 1 : ℕ) : ℝ)
  set v : ℝ := (K : ℝ) * η - ((2 * iy + 1 : ℕ) : ℝ)
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hu_bd : |u| ≤ 1 := by
    dsimp [u]; rw [abs_le]
    have h0 := (div_le_iff₀ hKr).mp hξ0
    have h1 := (le_div_iff₀ hKr).mp hξ1
    push_cast; constructor <;> linarith
  have hv_bd : |v| ≤ 1 := by
    dsimp [v]; rw [abs_le]
    have h0 := (div_le_iff₀ hKr).mp hη0
    have h1 := (le_div_iff₀ hKr).mp hη1
    push_cast; constructor <;> linarith
  have hξ_u : ξ = ((2 * ix + 1 : ℕ) + u) / (K : ℝ) := by
    dsimp [u]; field_simp [hKr.ne']; ring
  have hη_v : η = ((2 * iy + 1 : ℕ) + v) / (K : ℝ) := by
    dsimp [v]; field_simp [hKr.ne']; ring
  have hk3 : Nat.mul K2 K = K2 * K := rfl
  have hus' : |(specN.scale : ℝ) * us_r -
      (evalPoly33 cp.pUs ξ η + (snToInt specN.cd_int : ℝ))| ≤ (specN.e_us : ℝ) := by
    rw [hscN_cast, hcd_eq, heus]; exact hus
  have hut' : |(specN.scale : ℝ) * ut_r -
      (evalPoly33 cp.pUt ξ η + (snToInt (false, (0 : ℕ)) : ℝ))| ≤ (specN.e_ut : ℝ) := by
    rw [hscN_cast, hsh0, add_zero, heut]; exact hut
  have huss' : |(specN.scale : ℝ) * uss_r -
      (evalPoly33 cp.pUss ξ η + (snToInt (false, (0 : ℕ)) : ℝ))| ≤ (specN.e_uss : ℝ) := by
    rw [hscN_cast, hsh0, add_zero, heuss]; exact huss
  have hust' : |(specN.scale : ℝ) * ust_r -
      (evalPoly33 cp.pUst ξ η + (snToInt (false, (0 : ℕ)) : ℝ))| ≤ (specN.e_ust : ℝ) := by
    rw [hscN_cast, hsh0, add_zero, heust]; exact hust
  have hutt' : |(specN.scale : ℝ) * utt_r -
      (evalPoly33 cp.pUtt ξ η + (snToInt (false, (0 : ℕ)) : ℝ))| ≤ (specN.e_utt : ℝ) := by
    rw [hscN_cast, hsh0, add_zero, heutt]; exact hutt
  have a_us := affFromPolyN_sound hQ hscN_pos hcp.1 hK hK2 hk3 hK6
    rfl rfl rfl rfl rfl rfl hu_bd hv_bd hξ_u hη_v hus'
  have a_ut := affFromPolyN_sound hQ hscN_pos hcp.2.1 hK hK2 hk3 hK6
    rfl rfl rfl rfl rfl rfl hu_bd hv_bd hξ_u hη_v hut'
  have a_uss := affFromPolyN_sound hQ hscN_pos hcp.2.2.1 hK hK2 hk3 hK6
    rfl rfl rfl rfl rfl rfl hu_bd hv_bd hξ_u hη_v huss'
  have a_ust := affFromPolyN_sound hQ hscN_pos hcp.2.2.2.1 hK hK2 hk3 hK6
    rfl rfl rfl rfl rfl rfl hu_bd hv_bd hξ_u hη_v hust'
  have a_utt := affFromPolyN_sound hQ hscN_pos hcp.2.2.2.2 hK hK2 hk3 hK6
    rfl rfl rfl rfl rfl rfl hu_bd hv_bd hξ_u hη_v hutt'
  have hcore := checkLeafAffIntsN_sound hQ hM2d_pos hu_bd hv_bd
    a_us a_ut a_uss a_ust a_utt hok vx vy
  rwa [hM2n_cast, hM2d_cast] at hcore

private theorem checkCertTreeAff_sound (Q : ℕ) (hQ : 0 < Q) (spec : GlideCertSpec)
    (hSV : 0 < spec.S_V) (hDg : 0 < spec.D_geom) (hM2den : 0 < spec.M2_den)
    (hM2num : 0 ≤ spec.M2_num) (hverr : 0 ≤ spec.v_err) (hcderr : 0 ≤ spec.cd_err)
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
      checkCertTreeAff Q (toAffSpecN spec) cpN t ix iy K K2 K6 = true →
      (2 * (ix : ℝ)) / (K : ℝ) ≤ ξ → ξ ≤ (2 * (ix : ℝ) + 2) / (K : ℝ) →
      (2 * (iy : ℝ)) / (K : ℝ) ≤ η → η ≤ (2 * (iy : ℝ) + 2) / (K : ℝ) →
      ((uss_r + us_r ^ 2) * vx + (ust_r + us_r * ut_r) * vy) ^ 2 +
        ((ust_r + us_r * ut_r) * vx + (utt_r + ut_r ^ 2) * vy) ^ 2 ≤
        ((spec.M2_num : ℝ) / (spec.M2_den : ℝ)) * (us_r ^ 2 + ut_r ^ 2) * (vx ^ 2 + vy ^ 2) := by
  intro t
  induction t with
  | L =>
      intro ix iy K K2 K6 hK hK2 hK6 hok hξ0 hξ1 hη0 hη1
      exact checkLeafAffN_sound Q hQ spec hSV hDg hM2den hM2num hverr hcderr cp cpN hcp
        hK hK2 hK6 hok hξ0 hξ1 hη0 hη1 hus hut huss hust hutt vx vy
  | Q t00 t10 t01 t11 ih00 ih10 ih01 ih11 =>
      intro ix iy K K2 K6 hK hK2 hK6 hok hξ0 hξ1 hη0 hη1
      dsimp only [checkCertTreeAff] at hok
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

/-- Global gradient-ratio bound `‖glideExpHessian w‖ ≤ M * ‖∇f w‖` certified from
`checkCertGridAff` plus a tail bound `c_drift² + B² ≤ M²`. -/
theorem norm_glideExpHessian_le_of_checkCertGridAff (Q : ℕ) (hQ : 0 < Q) (spec : GlideCertSpec)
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
    (hgrid : checkCertGridAff Q spec Vint trees = true) :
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
      dsimp only [checkCertGridAff] at hgrid
      have hk_nat : (lt + (spec.Nh : ℤ)).toNat < 2 * spec.Nh := by
        zify; rw [Int.toNat_of_nonneg (by omega)]; omega
      have hgrid1 := List.all_eq_true.mp hgrid ks (List.mem_range.mpr hks_lt)
      have hcell_ok := List.all_eq_true.mp hgrid1 _ (List.mem_range.mpr hk_nat)
      dsimp only [checkCertCellAff] at hcell_ok
      have hlt_eq : ((lt + (spec.Nh : ℤ)).toNat : ℤ) - (spec.Nh : ℤ) = lt := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hlt_eq] at hcell_ok
      have hcp := cellPolysAff_sound spec hM hDg hverr
        hk_s hk_t hk_ss hk_st hk_tt hBht Vtab Vint hV hcd
        (ks := (ks : ℤ)) (lt := lt) (s := s₀) (t := t₀)
        (by exact_mod_cast hks0) (by exact_mod_cast hks1) hlt0 hlt1
      rcases hcp with ⟨hξ0, hξ1, hη0, hη1, hus_c, hut_c, huss_c, hust_c, hutt_c⟩
      have hcpN : poly33NToPoly33 (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUsPos
            (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUsNeg =
            (buildCellPolysAff spec Vint (ks : ℤ) lt).pUs ∧
          poly33NToPoly33 (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUtPos
            (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUtNeg =
            (buildCellPolysAff spec Vint (ks : ℤ) lt).pUt ∧
          poly33NToPoly33 (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUssPos
            (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUssNeg =
            (buildCellPolysAff spec Vint (ks : ℤ) lt).pUss ∧
          poly33NToPoly33 (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUstPos
            (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUstNeg =
            (buildCellPolysAff spec Vint (ks : ℤ) lt).pUst ∧
          poly33NToPoly33 (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUttPos
            (buildCellPolysNAff spec Vint (ks : ℤ) lt).pUttNeg =
            (buildCellPolysAff spec Vint (ks : ℤ) lt).pUtt := by
        dsimp only [buildCellPolysNAff]
        exact ⟨splitPoly33_sound _, splitPoly33_sound _, splitPoly33_sound _,
          splitPoly33_sound _, splitPoly33_sound _⟩
      have hbox := checkCertTreeAff_sound Q hQ spec hSV hDg hM2den hM2num hverr hcderr
        (buildCellPolysAff spec Vint (ks : ℤ) lt) (buildCellPolysNAff spec Vint (ks : ℤ) lt) hcpN
        hus_c hut_c huss_c hust_c hutt_c vx vy
        ((trees.getD ks #[]).getD (lt + (spec.Nh : ℤ)).toNat .L)
        0 0 2 4 64 (by norm_num) (by norm_num) (by norm_num) hcell_ok
        (by simpa using hξ0) (by simpa using hξ1)
        (by simpa using hη0) (by simpa using hη1)
      have hM2_le : ((spec.M2_num : ℝ) / (spec.M2_den : ℝ)) * (us0 ^ 2 + ut0 ^ 2) *
            (vx ^ 2 + vy ^ 2) ≤
          M ^ 2 * (us0 ^ 2 + ut0 ^ 2) * (vx ^ 2 + vy ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 (by positivity)) (by positivity)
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
