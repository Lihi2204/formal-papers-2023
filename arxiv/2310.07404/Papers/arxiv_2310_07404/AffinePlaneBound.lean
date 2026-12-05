module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.PrimeFactorBound

/-!
# Affine Plane Orbit Bound and Section 3 Cotangent Order Witness

Formalizes the unconditional affine plane (`N = 2`) orbit bound `n ≤ 24`
of Minchan Kang, *Integral periodic orbits on affine spaces* (`arXiv:2310.07404v1`), together
with the explicit `N = 1` integral affine endomorphism `g(x) = -x - 2` demonstrating why the
cotangent action order `h` divides `2 * g(D̃)` rather than `g(D̃)` when `ord_2(g(0)) = 1`.

## Main declarations

* `Papers.arxiv_2310_07404.primitivePeriod_affinePlane_bound`: proves unconditionally on
  `𝔸^2(ℤ)` that every periodic integral point satisfies `primitivePeriod ≤ 24` and
  `primitivePeriod ∣ primeFactorBound 2` (`= 144`).
* `Papers.arxiv_2310_07404.primitivePeriod_affinePlane_le_twentyFour`,
  `Papers.arxiv_2310_07404.affinePlane_orbit_le_twentyFour`: unconditional headline bound `≤ 24`
  on primitive periods and periodic orbit sizes on `𝔸^2(ℤ)`.
* `Papers.arxiv_2310_07404.planePeriodSixEndo`,
  `Papers.arxiv_2310_07404.planePeriodSixPoint`,
  `Papers.arxiv_2310_07404.planePeriodSix_witness`: explicit intended-domain non-vacuity witness
  on `𝔸^2(ℤ)` realizing an integral periodic orbit of exact size `6` (Section 1 remark, line 194).
* `Papers.arxiv_2310_07404.erratumEndoOne`,
  `Papers.arxiv_2310_07404.cotangent_action_order_not_dvd_matrixOrderG_example`: explicit `N = 1`
  witness `g(x) = -x - 2` with `primitivePeriod = 2`, `matrixOrderG = 1`, and non-trivial
  induced cotangent permutation on `CotangentSpace A`.

## Source correspondence

* Section 1 (`Introduction`, , lines 191–194 of
  `main.tex`, `arXiv:2310.07404v1`).
* Section 3 (`A Tighter Upper Bound`, proof of , lines 321–333 of
  `main.tex`, `arXiv:2310.07404v1`).

## Formalization notes

In Section 3 (, lines 308–314), the proof asserts that `f_*` on `𝔫 / 𝔫^2` is
represented by `diag(1, D̃)` and that its order `h` divides `g(D̃)`. At `N = 1`, `g(x) = -x - 2`
satisfies `g(0) ≡ 0 mod 2`, has primitive period `2^1 = 2` at `0`, and has `D̃ = (1)` with
`g(D̃) = 1`, yet `restrictCyclicPerm` acts non-trivially on `CotangentSpace A` (`h = 2 ∤ 1`).
Combining `h ∣ 2 g(D̃)` with `twoAdic_plane_period_ne_eight` establishes
(`n ≤ 24`) unconditionally.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix BigOperators

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

section AffinePlane

/-- Unconditional affine plane period bound and divisibility (, lines 191–193
and 322–333 of `arXiv:2310.07404v1`): every periodic integral point `P` on `𝔸^2(ℤ)` satisfies
`primitivePeriod (endoPointStep f) P ≤ 24` and
`primitivePeriod (endoPointStep f) P ∣ primeFactorBound 2`. -/
theorem primitivePeriod_affinePlane_bound
    (f : 𝔸(Fin 2; Spec (.of ℤ)) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    primitivePeriod (endoPointStep f) P ≤ 24 ∧
      primitivePeriod (endoPointStep f) P ∣ primeFactorBound 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := primitivePeriod (endoPointStep f) P
  have hn_pos : 0 < n := primitivePeriod_pos hP
  set m := primitivePeriod (endoPointOverStep (reduceModPEndo 2 2 f)) (reduceModPPoint 2 2 P)
  have hm1 : 1 ≤ m := localPeriod_pos hP
  have hmle : m ≤ 4 := localPeriod_le f P
  have hm_dvd : m ∣ n := primitivePeriod_reduceModP_dvd hP
  let fm := iterateEndo f m
  let g := conjByIntPoint P fm
  have hmod_g : ∀ i, (2 : ℤ) ∣ intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g) i := by
    intro i
    rw [intPointEquiv_zeroSection_conjByIntPoint, Pi.sub_apply]
    change ((2 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2, Int.cast_sub, sub_eq_zero]
    have h1 : (fun j ↦ (intPointEquiv 2 (P ≫ fm) j : ZMod 2)) =
        (fun j ↦ (intPointEquiv 2 P j : ZMod 2)) := by
      have hred_m :
          (endoPointOverStep (reduceModPEndo 2 2 f))^[m] (reduceModPPoint 2 2 P) =
            reduceModPPoint 2 2 P :=
        iterate_primitivePeriod _ _
      have hcoe := congrArg Subtype.val hred_m
      have h1_endo := congrArg Subtype.val (reduceModPEndo_iterateEndo (p := 2) f m)
      have h1_pt := congrArg Subtype.val (reduceModPPoint_comp (p := 2) P (iterateEndo f m))
      dsimp only at h1_endo h1_pt
      rw [iterate_endoPointOverStep_coe, ← h1_endo, ← h1_pt] at hcoe
      have hpt := congrArg (affPointEquiv 2 (ZMod 2)) (Subtype.ext hcoe)
      simpa only [affPointEquiv_reduceModPPoint] using hpt
    exact congrFun h1 i
  have hg_zero : reduceModPPoint 2 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g) =
      reduceModPPoint 2 2 (zeroSection (Fin 2) (Spec (.of ℤ))) := by
    apply (affPointEquiv 2 (ZMod 2)).injective
    ext i
    rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint]
    dsimp only
    rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hmod_g i)
  have hstep_fm :
      endoPointStep (S := Spec (.of ℤ)) fm = (endoPointStep (S := Spec (.of ℤ)) f)^[m] :=
    funext fun Q ↦ (iterate_endoPointStep f Q m).symm
  have hg_isPer : IsPeriodicPoint (endoPointStep g) (zeroSection (Fin 2) (Spec (.of ℤ))) := by
    rw [isPeriodicPoint_zeroSection_conjByIntPoint_iff P fm, hstep_fm]
    exact isPeriodicPoint_iterate hP m
  obtain ⟨d, e, hd1, hd_dvd_gord, hg_per⟩ :=
    local_global_fixed_mod_p_decomposition (p := 2) (by decide : 0 < 2) g hg_isPer hmod_g
  let D₀ := (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
  have hdle : d ≤ 3 :=
    (Nat.le_of_dvd (matrixOrderG_pos (by decide : 0 < 2) D₀) hd_dvd_gord).trans
      (matrixOrderG_le (by decide : 0 < 2) D₀)
  have hn_div : n / m = d * 2 ^ e := by
    rw [← hg_per, primitivePeriod_zeroSection_conjByIntPoint P fm, hstep_fm,
      primitivePeriod_iterate_of_dvd hP hm_dvd]
  have hn_eq : n = m * d * 2 ^ e := by
    calc n = m * (n / m) := (Nat.mul_div_cancel' hm_dvd).symm
      _ = m * (d * 2 ^ e) := by rw [hn_div]
      _ = m * d * 2 ^ e := by ring
  obtain ⟨_, hval_2⟩ :=
    twoAdic_exponent_le_of_fixed_mod_two (by decide : 2 ≤ 2) g hg_zero hg_per hd_dvd_gord
  set g_ord := matrixOrderG (by decide : 0 < 2) D₀
  have hgord_pos : 0 < g_ord := matrixOrderG_pos (by decide : 0 < 2) D₀
  have hgord_le : g_ord ≤ 3 := matrixOrderG_le (by decide : 0 < 2) D₀
  have hgord3_geom : g_ord = 3 → D₀ ^ 3 = 1 ∧ ∑ s ∈ Finset.range 3, D₀ ^ s = 0 := by
    intro hg3
    have hid3 : IsIdempotentElem (D₀ ^ 3) := by
      rw [← hg3]; exact isIdempotentElem_pow_matrixOrderG (by decide : 0 < 2) D₀
    have hnot1 : ¬ IsIdempotentElem (D₀ ^ 1) := fun h ↦ by
      have := matrixOrderG_min (by decide : 0 < 2) D₀ (k := 1) (by decide)
        ((isDiagZeroOne_iff_isIdempotentElem _).mpr h)
      omega
    have hnot2 : ¬ IsIdempotentElem (D₀ ^ 2) := fun h ↦ by
      have := matrixOrderG_min (by decide : 0 < 2) D₀ (k := 2) (by decide)
        ((isDiagZeroOne_iff_isIdempotentElem _).mpr h)
      omega
    have hch := Matrix.aeval_self_charpoly D₀
    have hdeg : D₀.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmonic : D₀.charpoly.Monic := Matrix.charpoly_monic D₀
    let c₀ : ZMod 2 := D₀.charpoly.coeff 0
    let c₁ : ZMod 2 := D₀.charpoly.coeff 1
    have hpoly_eq : D₀.charpoly =
        Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
      ext k
      rcases k with _ | _ | _ | k
      · simp [c₀]
      · simp [c₁]
      · have hc2 : D₀.charpoly.coeff 2 = 1 := by
          have hlc : D₀.charpoly.coeff D₀.charpoly.natDegree = 1 := hmonic.leadingCoeff
          rwa [hdeg] at hlc
        simp [hc2]
      · have hk_gt : D₀.charpoly.natDegree < k + 3 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, Polynomial.coeff_X_pow]
    rw [hpoly_eq] at hch
    simp only [map_add, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hch
    have h2 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero (M i j)
    have h2mul :
        ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), (2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * M = 0 :=
      fun M ↦ by rw [two_mul, h2]
    have h2one : (2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hD2 : D₀ ^ 2 = c₁ • D₀ + c₀ • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      have hch' : D₀ ^ 2 + (c₁ • D₀ + c₀ • 1) = 0 := by
        simpa [mul_one, add_assoc] using hch
      calc D₀ ^ 2 = D₀ ^ 2 + (c₁ • D₀ + c₀ • 1) + (c₁ • D₀ + c₀ • 1) := by
            rw [add_assoc (D₀ ^ 2), h2, add_zero]
        _ = c₁ • D₀ + c₀ • 1 := by rw [hch', zero_add]
    have h2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
    rcases h2_cases c₀ with hc₀ | hc₀ <;> rcases h2_cases c₁ with hc₁ | hc₁
    · exfalso; apply hnot2; change D₀ ^ 2 * D₀ ^ 2 = D₀ ^ 2; simp [hD2, hc₀, hc₁]
    · exfalso; apply hnot1; change D₀ ^ 1 * D₀ ^ 1 = D₀ ^ 1
      have hD2' : D₀ ^ 2 = D₀ := by simpa [hc₀, hc₁] using hD2
      rw [pow_one, ← sq, hD2']
    · exfalso; apply hnot2; change D₀ ^ 2 * D₀ ^ 2 = D₀ ^ 2
      have hD2' : D₀ ^ 2 = 1 := by simpa [hc₀, hc₁] using hD2
      rw [hD2', mul_one]
    · have hD2' : D₀ ^ 2 = D₀ + 1 := by simpa [hc₀, hc₁] using hD2
      have hgeom' : ∑ s ∈ Finset.range 3, D₀ ^ s = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
          pow_one, hD2']
        abel_nf; simp [h2one]
      refine ⟨?_, hgeom'⟩
      calc D₀ ^ 3 = D₀ ^ 2 * D₀ := pow_succ D₀ 2
        _ = (D₀ + 1) * D₀ := by rw [hD2']
        _ = D₀ ^ 2 + D₀ := by rw [add_mul, one_mul, sq]
        _ = (D₀ + 1) + D₀ := by rw [hD2']
        _ = 1 := by abel_nf; simp [h2mul]
  have hgord3_bound : g_ord = 3 → d * 2 ^ e ≤ 6 ∧ d * 2 ^ e ∣ 12 := by
    intro hg3
    obtain ⟨hD3, hgeom3⟩ := hgord3_geom hg3
    let g₁ := iterateEndo g d
    have hstep_g₁ :
        endoPointStep (S := Spec (.of ℤ)) g₁ = (endoPointStep (S := Spec (.of ℤ)) g)^[d] :=
      funext fun Q ↦ (iterate_endoPointStep g Q d).symm
    have hg₁_per :
        primitivePeriod (endoPointStep g₁) (zeroSection (Fin 2) (Spec (.of ℤ))) = 2 ^ e := by
      rw [hstep_g₁, primitivePeriod_iterate_of_dvd hg_isPer ⟨2 ^ e, hg_per⟩,
        hg_per, Nat.mul_div_cancel_left _ hd1]
    have hg₁_mod :
        ∀ c : Fin 2, (2 : ℤ) ∣ intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g₁) c := by
      intro c
      obtain ⟨q, hq⟩ := dvd_intPointEquiv_zeroSection_iterateEndo g
        (fun c' ↦ by rw [pow_one]; exact hmod_g c') d c
      rw [pow_one] at hq
      exact ⟨q, hq⟩
    have hd_cases : d = 1 ∨ d = 3 := by
      have hd3 : d ∣ 3 := hg3 ▸ hd_dvd_gord
      have hd_le3 : d ≤ 3 := Nat.le_of_dvd (by decide) hd3
      interval_cases d <;> simp_all
    rcases hd_cases with rfl | rfl
    · have hidemp3 :
          IsIdempotentElem (((intEndoJacobianAtZero g₁).map (Int.castRingHom (ZMod 2))) ^ 3) := by
        have hD1_eq : (intEndoJacobianAtZero g₁).map (Int.castRingHom (ZMod 2)) = D₀ := by
          dsimp only [g₁, D₀]; rw [iterateEndo_one]
        rw [hD1_eq, hD3]
        exact mul_one 1
      have he_le2 : e ≤ 2 :=
        twoAdic_exponent_le_of_idempotent_odd_pow (r := 3) g₁ hg₁_per hg₁_mod ⟨1, rfl⟩ hidemp3
      have h2e_dvd : 2 ^ e ∣ 4 := pow_dvd_pow 2 he_le2
      have h2e_le : 2 ^ e ≤ 4 := Nat.le_of_dvd (by decide) h2e_dvd
      exact ⟨by omega, by simpa using h2e_dvd.trans (by decide : 4 ∣ 12)⟩
    · by_cases he1 : e ≤ 1
      · have h2e_dvd : 2 ^ e ∣ 2 := pow_dvd_pow 2 he1
        have h2e_le : 2 ^ e ≤ 2 := Nat.le_of_dvd (by decide) h2e_dvd
        exact ⟨by omega, (mul_dvd_mul_left 3 h2e_dvd).trans (by decide : 6 ∣ 12)⟩
      · have hgt1 : 1 < e := by omega
        obtain ⟨hloc, hpres, π, hπ_surj, hπ_inter⟩ := orbit_cotangent_intertwine g₁ hg₁_per hg₁_mod
        let σA := (restrictCyclicPerm _ hpres).toRingHom
        have : IsLocalHom σA := instIsLocalHomRestrictCyclicPerm _ hpres
        let φ := @localCotangentMap _ _ _ hloc _ hloc σA inferInstance
        let u₁ : Fin 2 → ZMod 2 :=
          fun c ↦ ((intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g₁) c / 2 : ℤ) : ZMod 2)
        let Dtilde₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
          (intEndoJacobianAtZero g₁).map (Int.castRingHom (ZMod 2))
        have hD1_eq : Dtilde₁ = 1 := by
          have h1 := intEndoJacobianAtZero_iterateEndo_map_zmod (p := 2) g hmod_g 3
          dsimp only [Dtilde₁, g₁, D₀] at *; rw [h1, hD3]
        have hu1_eq : u₁ = 0 := by
          ext c
          dsimp only [u₁, g₁]
          have hgs := intEndo_iterate_zero_geomSum_mod (p := 2) (r := 1) g
            (fun c' ↦ by rw [pow_one]; exact hmod_g c') 3 c
          norm_num [Int.modEq_iff_dvd] at hgs
          have h4_sum : (4 : ℤ) ∣
              ((∑ j ∈ Finset.range 3, intEndoJacobianAtZero g ^ j) *ᵥ
                intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ g)) c := by
            have hmat2 : ∀ r s : Fin 2,
                (2 : ℤ) ∣ (∑ j ∈ Finset.range 3, intEndoJacobianAtZero g ^ j) r s := by
              intro r s
              change ((2 : ℕ) : ℤ) ∣ _
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2]
              have hentry := congrFun (congrFun hgeom3 r) s
              have hmap : ((Int.castRingHom (ZMod 2)).mapMatrix
                  (∑ j ∈ Finset.range 3, intEndoJacobianAtZero g ^ j)) =
                  ∑ j ∈ Finset.range 3, D₀ ^ j := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_pow]; rfl
              have hentry' := congrFun (congrFun hmap r) s
              rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hentry'
              exact hentry'.trans hentry
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.dvd_sum fun s _ ↦ ?_
            obtain ⟨qa, hqa⟩ := hmat2 c s
            obtain ⟨qb, hqb⟩ := hmod_g s
            exact ⟨qa * qb, by rw [hqa, hqb]; ring⟩
          have h4_g3 : (4 : ℤ) ∣
              intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ iterateEndo g 3) c := by
            have hsub := dvd_sub h4_sum hgs
            simpa using hsub
          obtain ⟨q, hq⟩ := h4_g3
          have hdiv2 :
              intPointEquiv 2 (zeroSection (Fin 2) (Spec (.of ℤ)) ≫ iterateEndo g 3) c / 2 =
                2 * q := by
            rw [hq, show (4 : ℤ) * q = 2 * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ (by decide)]
          have h2q : ((2 * q : ℤ) : ZMod 2) = 0 := by
            rw [Int.cast_mul]
            exact zero_mul _
          rw [hdiv2]; exact h2q
        have hφ_id : ∀ v, φ^[2 ^ 0] v = v := by
          intro v
          obtain ⟨z, rfl⟩ := hπ_surj v
          rw [pow_zero, Function.iterate_one]
          refine (hπ_inter z).trans ?_
          congr 1
          change cotangentLiftMap u₁ Dtilde₁ᵀ z = z
          rw [hu1_eq, hD1_eq]
          ext <;> simp
        have hsub :=
          fakhruddin_suborbit_bound (s := 0) (by omega : 0 < e) g₁ hg₁_per hg₁_mod hloc hpres hφ_id
        omega
  refine ⟨?_, primitivePeriod_dvd_primeFactorBound (by decide : 0 < 2) f P hP⟩
  interval_cases hg3 : g_ord
  · have hd_eq : d = 1 := Nat.eq_one_of_dvd_one hd_dvd_gord
    have he_le : e ≤ 2 := by omega
    have h2e : 2 ^ e ≤ 4 := Nat.pow_le_pow_right (by decide) he_le
    calc n = m * d * 2 ^ e := hn_eq
      _ ≤ 4 * 1 * 4 := Nat.mul_le_mul (Nat.mul_le_mul hmle (by omega)) h2e
      _ ≤ 24 := by decide
  · have hde_dvd4 : d * 2 ^ e ∣ 4 := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (pow_one 2 ▸ hd_dvd_gord)
      have hvd_eq : multiplicity 2 d = k := by rw [hk, Nat.multiplicity_prime_pow]
      rw [hk, ← pow_add]
      exact pow_dvd_pow 2 (by omega : k + e ≤ 2)
    have hde_le4 : d * 2 ^ e ≤ 4 := Nat.le_of_dvd (by decide) hde_dvd4
    calc n = m * (d * 2 ^ e) := by rw [hn_eq]; ring
      _ ≤ 4 * 4 := Nat.mul_le_mul hmle hde_le4
      _ ≤ 24 := by decide
  · obtain ⟨hde_le6, _⟩ := hgord3_bound rfl
    calc n = m * (d * 2 ^ e) := by rw [hn_eq]; ring
      _ ≤ 4 * 6 := Nat.mul_le_mul hmle hde_le6
      _ = 24 := rfl

/-- Every integral point on the affine plane `𝔸(Fin 2; Spec (.of ℤ))` has primitive period at most
`24` (and `0` if not periodic), formalizing  of `arXiv:2310.07404v1`. -/
theorem primitivePeriod_affinePlane_le_twentyFour
    (f : 𝔸(Fin 2; Spec (.of ℤ)) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ))) :
    primitivePeriod (endoPointStep f) P ≤ 24 := by
  by_cases hP : IsPeriodicPoint (endoPointStep f) P
  · exact (primitivePeriod_affinePlane_bound f P hP).1
  · rw [(primitivePeriod_eq_zero_iff _ _).mpr hP]; exact Nat.zero_le 24

/-- Every integral periodic orbit on the affine plane `𝔸(Fin 2; Spec (.of ℤ))` has size at most
`24` ( of `arXiv:2310.07404v1`). -/
theorem affinePlane_orbit_le_twentyFour
    (f : 𝔸(Fin 2; Spec (.of ℤ)) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    (orbit (endoPointStep f) P).ncard ≤ 24 := by
  rw [ncard_orbit_eq_primitivePeriod hP]
  exact (primitivePeriod_affinePlane_bound f P hP).1

end AffinePlane

section AffinePlaneWitness

/-- The linear integral endomorphism `(x, y) ↦ (y, -x + y)` on `𝔸^2_ℤ` (companion of the
cyclotomic polynomial `t^2 - t + 1`), realizing an integral periodic orbit of exact size `6` as
noted in Section 1 (`main.tex`, line 194). -/
noncomputable def planePeriodSixEndo : 𝔸(Fin 2; Spec (.of ℤ)) ⟶ 𝔸(Fin 2; Spec (.of ℤ)) :=
  (intEndoEquiv 2).symm
    (fun i ↦ if i = 0 then MvPolynomial.X 1 else -MvPolynomial.X 0 + MvPolynomial.X 1)

/-- The integral point `(1, 0) ∈ 𝔸^2(ℤ)` used as the basepoint of the period-`6` orbit of
`planePeriodSixEndo`. -/
noncomputable def planePeriodSixPoint : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ)) :=
  (intPointEquiv 2).symm (fun i ↦ if i = 0 then 1 else 0)

/-- **Intended-domain non-vacuity witness on `𝔸^2(ℤ)`**: the point `(1, 0)` under
`(x, y) ↦ (y, -x + y)` is periodic with exact primitive period and orbit size `6`, instantiating
Theorems 1.2 (`affinePlane_orbit_le_twentyFour`) and 3.2
(`primitivePeriod_dvd_primeFactorBound`). -/
theorem planePeriodSix_witness :
    IsPeriodicPoint (endoPointStep planePeriodSixEndo) planePeriodSixPoint ∧
    primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint = 6 ∧
    (orbit (endoPointStep planePeriodSixEndo) planePeriodSixPoint).ncard = 6 ∧
    6 ∣ primeFactorBound 2 := by
  have hstep : ∀ Q : Spec (.of ℤ) ⟶ 𝔸(Fin 2; Spec (.of ℤ)),
      intPointEquiv 2 (endoPointStep planePeriodSixEndo Q) =
        fun i ↦ if i = 0 then intPointEquiv 2 Q 1
          else -(intPointEquiv 2 Q 0) + intPointEquiv 2 Q 1 := by
    intro Q
    ext i
    rw [endoPointStep_def, intPointEquiv_comp]
    dsimp only [planePeriodSixEndo]
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> simp
  have h0 : intPointEquiv 2 planePeriodSixPoint = ![1, 0] := by
    rw [planePeriodSixPoint, Equiv.apply_symm_apply]
    ext i; fin_cases i <;> rfl
  let step : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun v i ↦ if i = 0 then v 1 else -(v 0) + v 1
  have hstep_vec : ∀ a b : ℤ, step ![a, b] = ![b, -a + b] := fun a b ↦ by
    ext i; fin_cases i <;> simp [step]
  have hiter : ∀ k : ℕ,
      intPointEquiv 2 ((endoPointStep planePeriodSixEndo)^[k] planePeriodSixPoint) =
        step^[k] ![1, 0] := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hs1 : step^[1] ![1, 0] = ![0, -1] := by
    rw [Function.iterate_one, hstep_vec]; ext i; fin_cases i <;> norm_num
  have hs2 : step^[2] ![1, 0] = ![-1, -1] := by
    rw [Function.iterate_succ_apply', hs1, hstep_vec]; ext i; fin_cases i <;> norm_num
  have hs3 : step^[3] ![1, 0] = ![-1, 0] := by
    rw [Function.iterate_succ_apply', hs2, hstep_vec]; ext i; fin_cases i <;> norm_num
  have hs4 : step^[4] ![1, 0] = ![0, 1] := by
    rw [Function.iterate_succ_apply', hs3, hstep_vec]; ext i; fin_cases i <;> norm_num
  have hs5 : step^[5] ![1, 0] = ![1, 1] := by
    rw [Function.iterate_succ_apply', hs4, hstep_vec]; ext i; fin_cases i <;> norm_num
  have hs6 : step^[6] ![1, 0] = ![1, 0] := by
    rw [Function.iterate_succ_apply', hs5, hstep_vec]; ext i; fin_cases i <;> norm_num
  have h6 : (endoPointStep planePeriodSixEndo)^[6] planePeriodSixPoint = planePeriodSixPoint := by
    apply (intPointEquiv 2).injective
    rw [hiter 6, hs6, h0]
  have hper : IsPeriodicPoint (endoPointStep planePeriodSixEndo) planePeriodSixPoint :=
    ⟨6, by decide, h6⟩
  have hne : ∀ k : ℕ, 0 < k → k < 6 →
      (endoPointStep planePeriodSixEndo)^[k] planePeriodSixPoint ≠ planePeriodSixPoint := by
    intro k hkpos hklt heq
    have hcoord := congrArg (intPointEquiv 2) heq
    rw [hiter k, h0] at hcoord
    interval_cases k
    · rw [hs1] at hcoord; have := congrFun hcoord 0; norm_num at this
    · rw [hs2] at hcoord; have := congrFun hcoord 0; norm_num at this
    · rw [hs3] at hcoord; have := congrFun hcoord 0; norm_num at this
    · rw [hs4] at hcoord; have := congrFun hcoord 0; norm_num at this
    · rw [hs5] at hcoord; have := congrFun hcoord 1; norm_num at this
  have hprim : primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint = 6 := by
    have hdvd : primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint ∣ 6 :=
      primitivePeriod_dvd_of_iterate_eq h6
    have hpos : 0 < primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint :=
      primitivePeriod_pos hper
    have hle : primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint ≤ 6 :=
      Nat.le_of_dvd (by decide) hdvd
    by_contra hne6
    exact hne _ hpos (by omega)
      (iterate_primitivePeriod (endoPointStep planePeriodSixEndo) planePeriodSixPoint)
  refine ⟨hper, hprim, ?_, ?_⟩
  · rw [ncard_orbit_eq_primitivePeriod hper, hprim]
  · rw [← hprim]
    exact (primitivePeriod_affinePlane_bound planePeriodSixEndo planePeriodSixPoint hper).2

end AffinePlaneWitness

section ErratumWitness

/-- The `N = 1` integral affine endomorphism `g(x) = -x - 2`, serving as a witness that
the cotangent action order `h` divides `2 * g(D̃)` rather than `g(D̃)` when `ord_2(g(0)) = 1`. -/
noncomputable def erratumEndoOne : 𝔸(Fin 1; Spec (.of ℤ)) ⟶ 𝔸(Fin 1; Spec (.of ℤ)) :=
  (intEndoEquiv 1).symm (fun _ ↦ -MvPolynomial.X 0 - MvPolynomial.C 2)

/-- **Section 3 cotangent-order witness**: `erratumEndoOne` (`g(x) = -x - 2` on `𝔸^1(ℤ)`) satisfies
`g(0) ≡ 0 mod 2`, has primitive period `2 ^ 1 = 2` at `0`, and has `matrixOrderG D̃ = 1`,
yet the induced cyclic permutation `restrictCyclicPerm` on `CotangentSpace A` is not the identity
(`h = 2 ∤ 1`). -/
theorem cotangent_action_order_not_dvd_matrixOrderG_example :
    reduceModPPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ)) ≫ erratumEndoOne) =
      reduceModPPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ))) ∧
    primitivePeriod (endoPointStep erratumEndoOne) (zeroSection (Fin 1) (Spec (.of ℤ))) = 2 ^ 1 ∧
    matrixOrderG (by decide : 0 < 1)
      ((intEndoJacobianAtZero erratumEndoOne).map (Int.castRingHom (ZMod 2))) = 1 ∧
    let pts : Fin (2 ^ 1) → (Fin 1 → ℤ_[2]) := fun i ↦
      affPointEquiv 1 ℤ_[2] ((endoPointOverStep (padicIntEndo 2 1 erratumEndoOne))^[i.1]
        (padicIntPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ)))))
    ∃ (hloc : IsLocalRing (orbitSubalgebra pts))
      (hpres : ∀ x ∈ orbitSubalgebra pts, cyclicPermAlgEquiv ℤ_[2] (2 ^ 1) x ∈ orbitSubalgebra pts),
      ∃ v : @IsLocalRing.CotangentSpace _ _ hloc,
        @localCotangentMap _ _ _ hloc _ hloc
          (restrictCyclicPerm (orbitSubalgebra pts) hpres : _ →+* _) inferInstance v ≠ v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hstep : ∀ Q : Spec (.of ℤ) ⟶ 𝔸(Fin 1; Spec (.of ℤ)),
      intPointEquiv 1 (Q ≫ erratumEndoOne) = fun _ ↦ -(intPointEquiv 1 Q 0) - 2 := by
    intro Q
    ext i
    fin_cases i
    rw [intPointEquiv_comp]
    dsimp only [erratumEndoOne]
    rw [Equiv.apply_symm_apply]
    simp [sub_eq_add_neg]
  have hmod : ∀ c : Fin 1,
      (2 : ℤ) ∣ intPointEquiv 1 (zeroSection (Fin 1) (Spec (.of ℤ)) ≫ erratumEndoOne) c := by
    intro c; fin_cases c; rw [hstep, intPointEquiv_zeroSection]; exact ⟨-1, by norm_num⟩
  have hg_zero : reduceModPPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ)) ≫ erratumEndoOne) =
      reduceModPPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ))) := by
    apply (affPointEquiv 1 (ZMod 2)).injective
    ext c; fin_cases c
    rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint]
    dsimp only
    rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hmod 0)
  have hper :
      primitivePeriod (endoPointStep erratumEndoOne)
        (zeroSection (Fin 1) (Spec (.of ℤ))) = 2 ^ 1 := by
    have h1 : endoPointStep erratumEndoOne (zeroSection (Fin 1) (Spec (.of ℤ))) ≠
        zeroSection (Fin 1) (Spec (.of ℤ)) := by
      intro h
      have h0 := congrArg (fun Q ↦ intPointEquiv 1 Q 0) h
      change intPointEquiv 1 (zeroSection (Fin 1) (Spec (.of ℤ)) ≫ erratumEndoOne) 0 =
        intPointEquiv 1 (zeroSection (Fin 1) (Spec (.of ℤ))) 0 at h0
      rw [hstep, intPointEquiv_zeroSection] at h0
      norm_num at h0
    have h2 : (endoPointStep erratumEndoOne)^[2] (zeroSection (Fin 1) (Spec (.of ℤ))) =
        zeroSection (Fin 1) (Spec (.of ℤ)) := by
      apply (intPointEquiv 1).injective
      ext c; fin_cases c
      change intPointEquiv 1
        ((zeroSection (Fin 1) (Spec (.of ℤ)) ≫ erratumEndoOne) ≫ erratumEndoOne) 0 =
        intPointEquiv 1 (zeroSection (Fin 1) (Spec (.of ℤ))) 0
      rw [hstep, hstep, intPointEquiv_zeroSection]
      ring
    have hdvd :
        primitivePeriod (endoPointStep erratumEndoOne)
          (zeroSection (Fin 1) (Spec (.of ℤ))) ∣ 2 :=
      primitivePeriod_dvd_of_iterate_eq h2
    have hle2 := Nat.le_of_dvd (by decide) hdvd
    have hpos :
        0 < primitivePeriod (endoPointStep erratumEndoOne)
          (zeroSection (Fin 1) (Spec (.of ℤ))) :=
      primitivePeriod_pos ⟨2, by decide, h2⟩
    have hne1 :
        primitivePeriod (endoPointStep erratumEndoOne)
          (zeroSection (Fin 1) (Spec (.of ℤ))) ≠ 1 := by
      intro heq1
      have hfix := iterate_primitivePeriod (endoPointStep erratumEndoOne)
        (zeroSection (Fin 1) (Spec (.of ℤ)))
      rw [heq1, Function.iterate_one] at hfix
      exact h1 hfix
    omega
  have hgord :
      matrixOrderG (by decide : 0 < 1)
        ((intEndoJacobianAtZero erratumEndoOne).map (Int.castRingHom (ZMod 2))) = 1 := by
    let Dtilde := (intEndoJacobianAtZero erratumEndoOne).map (Int.castRingHom (ZMod 2))
    apply le_antisymm _ (matrixOrderG_pos (by decide : 0 < 1) Dtilde)
    refine matrixOrderG_min (by decide : 0 < 1) Dtilde (by decide) ?_
    rw [isDiagZeroOne_iff_isIdempotentElem]
    have hD_eq : Dtilde = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Dtilde, erratumEndoOne, Matrix.map_apply, intEndoJacobianAtZero_def,
        jacobianAtZero_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq,
        map_sub, map_neg, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C]
      simp
    change Dtilde ^ 1 * Dtilde ^ 1 = Dtilde ^ 1
    rw [hD_eq]; simp
  refine ⟨hg_zero, hper, hgord, ?_⟩
  intro pts
  obtain ⟨hloc, hpres, _, _, _⟩ := orbit_cotangent_intertwine erratumEndoOne hper hmod
  refine ⟨hloc, hpres, ?_⟩
  let A := orbitSubalgebra pts
  have : IsLocalRing A := hloc
  have hpts0 : pts 0 0 = 0 := by
    dsimp only [pts]
    simp [padicIntPoint_zeroSection, affPointEquiv_zeroSection]
  have hpts1 : pts 1 0 = -2 := by
    dsimp only [pts]
    have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [h1, Function.iterate_one, affPointEquiv_endoPointOverStep]
    have hpad0 :
        affPointEquiv 1 ℤ_[2] (padicIntPoint 2 1 (zeroSection (Fin 1) (Spec (.of ℤ)))) = 0 := by
      rw [affPointEquiv_padicIntPoint]
      ext i
      simp [intPointEquiv_zeroSection]
    rw [hpad0]
    have hF : affEndoEquiv 1 ℤ_[2] (padicIntEndo 2 1 erratumEndoOne) 0 =
        -MvPolynomial.X 0 - MvPolynomial.C 2 := by
      have h1' := congrFun (affEndoEquiv_padicIntEndo (p := 2) erratumEndoOne) 0
      rw [h1']
      dsimp only [erratumEndoOne]
      rw [Equiv.apply_symm_apply]
      simp; rfl
    dsimp only
    rw [hF]
    simp
  let x : A := ⟨orbitEvalAlgHom pts (MvPolynomial.X 0), ⟨MvPolynomial.X 0, rfl⟩⟩
  have hx_val : ∀ k : Fin 2, x.1 k = pts k 0 := fun k ↦ MvPolynomial.eval_X (f := pts k) 0
  have hx_mem : x ∈ IsLocalRing.maximalIdeal A := by
    rw [mem_maximalIdeal_of_forall_dvd_sub (p := 2) A]
    intro i
    rw [hx_val]
    fin_cases i
    · change ((2 : ℕ) : ℤ_[2]) ∣ pts 0 0; rw [hpts0]; exact dvd_zero _
    · change ((2 : ℕ) : ℤ_[2]) ∣ pts 1 0; rw [hpts1]; exact ⟨-1, by norm_num⟩
  refine ⟨IsLocalRing.toCotangentSpace A ⟨x, hx_mem⟩, ?_⟩
  intro heq
  rw [localCotangentMap_toCotangentSpace,
    IsLocalRing.toCotangentSpace_apply,
    IsLocalRing.toCotangentSpace_apply,
    Ideal.toCotangent_eq] at heq
  have h4_dvd_sq : ∀ z ∈ (IsLocalRing.maximalIdeal A) ^ 2, (4 : ℤ_[2]) ∣ z.1 0 := by
    intro z hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [mem_maximalIdeal_of_forall_dvd_sub (p := 2) A] at ha hb
      obtain ⟨qa, hqa⟩ := ha 0
      obtain ⟨qb, hqb⟩ := hb 0
      refine ⟨qa * qb, ?_⟩
      change a.1 0 * b.1 0 = 4 * (qa * qb)
      rw [hqa, hqb]; ring
    · exact dvd_add hu hv
  have h4_dvd_diff := h4_dvd_sq _ heq
  change (4 : ℤ_[2]) ∣ (restrictCyclicPerm (orbitSubalgebra pts) hpres x).1 0 - x.1 0 at h4_dvd_diff
  have hdiff_val : (restrictCyclicPerm (orbitSubalgebra pts) hpres x).1 0 - x.1 0 = -2 := by
    change x.1 (0 + 1) - x.1 0 = -2
    rw [hx_val, hx_val, zero_add, hpts1, hpts0]; ring
  rw [hdiff_val] at h4_dvd_diff
  obtain ⟨q, hq⟩ := h4_dvd_diff
  have h2_dvd_one : ((2 : ℕ) : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
    refine ⟨-q, ?_⟩
    have hq' : (-2 : ℤ_[2]) = 2 * (2 * q) := by linear_combination hq
    have h2ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
    have h1 : (-1 : ℤ_[2]) = 2 * q := mul_left_cancel₀ h2ne (by linear_combination hq')
    linear_combination -h1
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p] at h2_dvd_one
  exact Ideal.IsMaximal.ne_top inferInstance ((Ideal.eq_top_iff_one _).mpr h2_dvd_one)

end ErratumWitness

end Papers.arxiv_2310_07404
