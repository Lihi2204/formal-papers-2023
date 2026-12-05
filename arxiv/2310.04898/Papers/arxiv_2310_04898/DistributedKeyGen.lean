module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, William J Buchanan, Craig
   Thomson, Baraq Ghaleb, Leandros Maglaras, Chris Eckl, "Scalable Multi-domain Trust
   Infrastructures for Segmented Networks", arXiv:2310.04898, https://arxiv.org/abs/2310.04898.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2310_04898.SecretSharing

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Pedersen DKG and Protocol 1: FROST Distributed Key Generation (Sections 2.3 & 3.2)

Formalizes Pedersen's Distributed Key Generation (Section 2.3, `main.tex:129–137`) and
Protocol 1: FROST Distributed Key Generation (Section 3.2, `main.tex:156–194`) of Grierson et al.,
*Scalable Multi-domain Trust Infrastructures for Segmented Networks* (`arXiv:2310.04898`):

1. **Round 1 Proof of Knowledge (PoK)** (`main.tex:169, 178`): Schnorr proof of knowledge of each
   participant's secret `s_j`, bridged 1:1 to `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`
   (`dkgPokVerify_iff_schnorr`, `dkgPok_complete`, `dkgPok_specialSoundness`), paired with a
   concrete counterexample (`dkg_pok_literal_check_counterexample`) for the omitted `π_1 • G` term
   in `main.tex:178`.
2. **Round 2 Share Distribution, Verification, and Key Derivation** (`main.tex:181–194`):
   Feldman verification of shares `f_j(x_ℓ)` (`dkg_share_verify_complete`,
   `dkg_share_verify_sound`), additive aggregation into Shamir shares of `∑_j s_j`
   (`dkg_signingShare_eq_shamir_sum`), group public key consistency
   (`dkg_groupPublicKey_eq_groupSecret_smul`), Lagrange reconstruction of both the distributed
   secret (`dkg_reconstruct_groupSecret`, `dkg_sum_lagrange_signingShares`) and the group public
   key from verification shares (`dkg_sum_lagrange_verificationShares`), and a concrete
   counterexample (`dkg_literal_constant_share_counterexample`) for the `f_j(j)` index slip in
   `main.tex:184`.
3. **Distributed Key Secrecy** (`main.tex:147`): as long as at least one participant samples its
   Shamir tail coefficients uniformly, the joint view of any unauthorized coalition (`|I| ≤ t - 1`)
   is uniformly distributed and independent of all secrets
   (`dkg_unauthorized_view_uniform_of_honest_party`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_04898

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SigmaProtocol

section PokVerify

variable {q : ℕ} [Fact q.Prime] {Party G CRS : Type*}
  [AddCommGroup G] [Module (ZMod q) G]

/-- Repaired Round 1 Step 5 (`main.tex:178`, restoring `π.2 • g` and passing `c0` rather than
`G • c0` to `H_pok`): verifies `π.1 = π.2 • g - H_pok(ℓ, crs, c0, π.1) • c0`. -/
def dkgPokVerify (g : G) (H_pok : Party → CRS → G → G → ZMod q)
    (crs : CRS) (l : Party) (c0 : G) (π : G × ZMod q) : Prop :=
  π.1 = π.2 • g - H_pok l crs c0 π.1 • c0

/-- Equivalence between `dkgPokVerify` and the Schnorr verification equation
`π.2 • g = π.1 + c • c0`. -/
theorem dkgPokVerify_iff (g : G) (H_pok : Party → CRS → G → G → ZMod q)
    (crs : CRS) (l : Party) (c0 : G) (π : G × ZMod q) :
    dkgPokVerify g H_pok crs l c0 π ↔ π.2 • g = π.1 + H_pok l crs c0 π.1 • c0 := by
  simp only [dkgPokVerify, eq_sub_iff_add_eq, eq_comm]

end PokVerify

section PokSchnorr

variable {q : ℕ} [Fact q.Prime] {Party CRS : Type*} {G : Type}
  [AddCommGroup G] [Module (ZMod q) G]

/-- Direct 1:1 bridge between Protocol 1 PoK verification and upstream
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`. -/
theorem dkgPokVerify_iff_schnorr [DecidableEq G] (g : G)
    (H_pok : Party → CRS → G → G → ZMod q)
    (crs : CRS) (l : Party) (c0 : G) (π : G × ZMod q) :
    dkgPokVerify g H_pok crs l c0 π ↔
      (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts c0 π.1 (H_pok l crs c0 π.1) π.2 := by
  rw [dkgPokVerify_iff, schnorr_accepts_iff, Function.Embedding.refl_apply]

/-- Special soundness of Protocol 1 Round 1 PoK via `schnorr_specialSoundness` (`CslibFrontier`):
two accepting proofs with the same commitment `R` and distinct challenges extract a secret `s`
satisfying `s • g = c0`. -/
theorem dkgPok_specialSoundness (g : G) (H_pok : Party → CRS → G → G → ZMod q)
    (crs₁ crs₂ : CRS) (l : Party) (c0 R : G) (μ₁ μ₂ : ZMod q)
    (hc : H_pok l crs₁ c0 R ≠ H_pok l crs₂ c0 R)
    (h₁ : dkgPokVerify g H_pok crs₁ l c0 (R, μ₁))
    (h₂ : dkgPokVerify g H_pok crs₂ l c0 (R, μ₂)) :
    linearExtract (Function.Embedding.refl (ZMod q)) c0 R
      (H_pok l crs₁ c0 R) μ₁ (H_pok l crs₂ c0 R) μ₂ • g = c0 := by
  classical
  exact schnorr_specialSoundness (ι := Function.Embedding.refl (ZMod q)) (g := g)
    c0 R (H_pok l crs₁ c0 R) μ₁ (H_pok l crs₂ c0 R) μ₂ hc
    ((dkgPokVerify_iff_schnorr g H_pok crs₁ l c0 (R, μ₁)).mp h₁)
    ((dkgPokVerify_iff_schnorr g H_pok crs₂ l c0 (R, μ₂)).mp h₂)

/-- Concrete counterexample to the literal PoK verification equation in `main.tex:178`
(`π_{ℓ0} = c_{ℓ0} • (-H(ℓ, crs, ..., π_{ℓ0}))`, omitting the response term `π_{ℓ1} • G`):
for `q = 5`, `g = 1`, `s = 1`, `k = 2`, and `H = 1`, the honest proof `(2, 3)` fails the
omitted-response equation `2 = (-1) • 1 = 4` while passing the repaired `dkgPokVerify`. -/
theorem dkg_pok_literal_check_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : ZMod 5 := 1
    let H_pok : Unit → Unit → ZMod 5 → ZMod 5 → ZMod 5 := fun _ _ _ _ => 1
    let s : ZMod 5 := 1
    let k : ZMod 5 := 2
    let R : ZMod 5 := k • g
    let μ : ZMod 5 := k + s * H_pok () () (s • g) R
    R ≠ (-H_pok () () (s • g) R) • (s • g) ∧
      dkgPokVerify g H_pok () () (s • g) (R, μ) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only [dkgPokVerify]
  refine ⟨by decide, by decide⟩

end PokSchnorr

section DKG

variable {q : ℕ} [Fact q.Prime] {Party G CRS : Type*} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Private inputs chosen by a single participant `P_j` in Protocol 1 (`main.tex:166–169`):
secret `s_j`, higher-degree polynomial coefficients `tailCoeffs`, and PoK nonce `k_j`. -/
@[ext]
structure DKGPartyInput (params : Shamir.Params (ZMod q) Party) where
  /-- Constant term `s_j` of `P_j`'s sharing polynomial `f_j`. -/
  secret : ZMod q
  /-- Higher-degree coefficients `(a_{j,1}, ..., a_{j,t-1})` of `f_j`. -/
  tailCoeffs : Shamir.Randomness params
  /-- Nonce `k_j` used for the Schnorr proof of knowledge of `s_j`. -/
  pokNonce : ZMod q

/-- Round 1 Step 3 (`main.tex:172`, including index `1`): participant `P_j`'s Feldman polynomial
commitment vector `c_j = (s_j • g, a_{j,1} • g, ..., a_{j,t-1} • g)`. -/
def dkgCommit {params : Shamir.Params (ZMod q) Party} (g : G) (inp : DKGPartyInput params) :
    Fin (params.threshold + 1) → G :=
  feldmanCommit g inp.secret inp.tailCoeffs

/-- The `0`-th commitment of `dkgCommit` is `inp.secret • g`. -/
@[simp] theorem dkgCommit_zero {params : Shamir.Params (ZMod q) Party} (g : G)
    (inp : DKGPartyInput params) :
    dkgCommit g inp 0 = inp.secret • g :=
  feldmanCommit_zero g inp.secret inp.tailCoeffs

/-- The `(i + 1)`-th commitment of `dkgCommit` is `inp.tailCoeffs i • g`. -/
@[simp] theorem dkgCommit_succ {params : Shamir.Params (ZMod q) Party} (g : G)
    (inp : DKGPartyInput params) (i : Fin params.threshold) :
    dkgCommit g inp i.succ = inp.tailCoeffs i • g :=
  feldmanCommit_succ g inp.secret inp.tailCoeffs i

/-- Round 1 Step 2 (`main.tex:169`): participant `P_j`'s Schnorr proof of knowledge
`π_j = (k_j • g, k_j + s_j * H_pok(j, crs, s_j • g, k_j • g))`. -/
def dkgPokProve {params : Shamir.Params (ZMod q) Party} (g : G)
    (H_pok : Party → CRS → G → G → ZMod q) (crs : CRS) (j : Party)
    (inp : DKGPartyInput params) : G × ZMod q :=
  let R := inp.pokNonce • g
  let c := H_pok j crs (inp.secret • g) R
  (R, inp.pokNonce + inp.secret * c)

/-- Completeness of Protocol 1 Round 1 PoK (`main.tex:169, 178`): every honest proof passes
`dkgPokVerify`. -/
theorem dkgPok_complete {params : Shamir.Params (ZMod q) Party} (g : G)
    (H_pok : Party → CRS → G → G → ZMod q) (crs : CRS) (j : Party)
    (inp : DKGPartyInput params) :
    dkgPokVerify g H_pok crs j (dkgCommit g inp 0) (dkgPokProve g H_pok crs j inp) := by
  rw [dkgPokVerify_iff, dkgCommit_zero]
  dsimp only [dkgPokProve]
  rw [add_smul, mul_comm inp.secret, mul_smul]

/-- Round 2 Step 1 (`main.tex:184`, sending `f_j(x_ℓ)` to `P_ℓ`): the Shamir share sent by dealer
`P_j` (with input `inp`) to recipient `P_ℓ`. -/
noncomputable def dkgShare (params : Shamir.Params (ZMod q) Party)
    (inp : DKGPartyInput params) (l : Party) : ZMod q :=
  Shamir.share params inp.tailCoeffs inp.secret l

/-- Round 2 Step 2 (`main.tex:187`, fixing `j^k` to `x_ℓ^i` in additive group notation):
Feldman verification of share `μ` received by `P_ℓ` against commitment vector `c`. -/
def dkgShareVerify (params : Shamir.Params (ZMod q) Party) (g : G)
    (c : Fin (params.threshold + 1) → G) (l : Party) (μ : ZMod q) : Prop :=
  feldmanVerify g (params.point l) c μ

/-- Completeness of Protocol 1 Round 2 share verification (`main.tex:187`). -/
theorem dkg_share_verify_complete (params : Shamir.Params (ZMod q) Party) (g : G)
    (inp : DKGPartyInput params) (l : Party) :
    dkgShareVerify params g (dkgCommit g inp) l (dkgShare params inp l) :=
  feldman_verify_complete params g inp.secret inp.tailCoeffs l

/-- Soundness of Protocol 1 Round 2 share verification when `g ≠ 0`. -/
theorem dkg_share_verify_sound (params : Shamir.Params (ZMod q) Party) (g : G) (hg : g ≠ 0)
    (inp : DKGPartyInput params) (l : Party) (μ : ZMod q)
    (hver : dkgShareVerify params g (dkgCommit g inp) l μ) :
    μ = dkgShare params inp l :=
  feldman_verify_sound params g hg inp.secret inp.tailCoeffs l μ hver

/-- Round 2 Step 3 (`main.tex:190`): participant `P_ℓ`'s combined private signing share
`sk_ℓ = ∑_j f_j(x_ℓ)`. -/
noncomputable def dkgSigningShare (params : Shamir.Params (ZMod q) Party)
    (inps : Party → DKGPartyInput params) (l : Party) : ZMod q :=
  ∑ j : Party, dkgShare params (inps j) l

/-- Round 2 Step 4 (`main.tex:193`): participant `P_ℓ`'s public verification share
`pk_ℓ = sk_ℓ • g`. -/
noncomputable def dkgVerificationShare (params : Shamir.Params (ZMod q) Party) (g : G)
    (inps : Party → DKGPartyInput params) (l : Party) : G :=
  dkgSigningShare params inps l • g

/-- `dkgVerificationShare` equals `dkgSigningShare • g`. -/
theorem dkgVerificationShare_eq (params : Shamir.Params (ZMod q) Party) (g : G)
    (inps : Party → DKGPartyInput params) (l : Party) :
    dkgVerificationShare params g inps l = dkgSigningShare params inps l • g := by
  rfl

/-- The implicit distributed group secret key `S = ∑_j s_j` (never materialized by any party). -/
def dkgGroupSecret {params : Shamir.Params (ZMod q) Party}
    (inps : Party → DKGPartyInput params) : ZMod q :=
  ∑ j : Party, (inps j).secret

/-- `dkgGroupSecret` equals the sum of all participants' individual secrets. -/
theorem dkgGroupSecret_eq {params : Shamir.Params (ZMod q) Party}
    (inps : Party → DKGPartyInput params) :
    dkgGroupSecret inps = ∑ j : Party, (inps j).secret := by
  rfl

/-- Round 2 Step 4 (`main.tex:193`): the group public key `pk = ∑_j c_{j,0}`. -/
def dkgGroupPublicKey {params : Shamir.Params (ZMod q) Party} (g : G)
    (inps : Party → DKGPartyInput params) : G :=
  ∑ j : Party, dkgCommit g (inps j) 0

/-- `dkgGroupPublicKey` equals the sum of the `0`-th Feldman commitments. -/
theorem dkgGroupPublicKey_eq {params : Shamir.Params (ZMod q) Party} (g : G)
    (inps : Party → DKGPartyInput params) :
    dkgGroupPublicKey g inps = ∑ j : Party, dkgCommit g (inps j) 0 := by
  rfl

/-- Additive homomorphism of Protocol 1 / Pedersen DKG (`main.tex:133, 190`): each party's
combined signing share `sk_ℓ` is a valid Shamir share of `dkgGroupSecret inps` under the summed
tail coefficients `∑_j (inps j).tailCoeffs`. -/
theorem dkg_signingShare_eq_shamir_sum (params : Shamir.Params (ZMod q) Party)
    (inps : Party → DKGPartyInput params) (l : Party) :
    dkgSigningShare params inps l =
      Shamir.share params (∑ j : Party, (inps j).tailCoeffs) (dkgGroupSecret inps) l := by
  dsimp only [dkgSigningShare, dkgShare, dkgGroupSecret]
  exact (Shamir.share_sum Finset.univ params
    (fun j => (inps j).tailCoeffs) (fun j => (inps j).secret) l).symm

/-- Consistency of the group public key (`main.tex:193`): `pk = ∑_j c_{j,0} = (∑_j s_j) • g`. -/
theorem dkg_groupPublicKey_eq_groupSecret_smul (params : Shamir.Params (ZMod q) Party) (g : G)
    (inps : Party → DKGPartyInput params) :
    dkgGroupPublicKey g inps = dkgGroupSecret inps • g := by
  simp only [dkgGroupPublicKey, dkgCommit_zero, dkgGroupSecret, Finset.sum_smul]

/-- Threshold secret reconstruction for Protocol 1 (`main.tex:133, 190`): any authorized coalition
`S` (`params.threshold + 1 ≤ S.card`) reconstructs `dkgGroupSecret inps` from its signing shares. -/
theorem dkg_reconstruct_groupSecret (params : Shamir.Params (ZMod q) Party)
    (inps : Party → DKGPartyInput params) {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun l : S => dkgSigningShare params inps l) =
      dkgGroupSecret inps := by
  simp_rw [dkg_signingShare_eq_shamir_sum]
  exact Shamir.reconstruct_share_eq_secret params
    (∑ j : Party, (inps j).tailCoeffs) (dkgGroupSecret inps) hS

/-- Explicit Lagrange linear combination of DKG signing shares over any authorized coalition `S`
equals `dkgGroupSecret inps`. -/
theorem dkg_sum_lagrange_signingShares (params : Shamir.Params (ZMod q) Party)
    (inps : Party → DKGPartyInput params) {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ l : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) l *
      dkgSigningShare params inps l = dkgGroupSecret inps := by
  have h := dkg_reconstruct_groupSecret params inps hS
  change Shamir.Polynomial.reconstruct (fun i : S => params.point i)
    (fun l : S => dkgSigningShare params inps l) = dkgGroupSecret inps at h
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h
  simpa only [mul_comm] using h

/-- Lagrange interpolation in the exponent for DKG verification shares (`main.tex:193, 221`):
combining verification shares `pk_ℓ` of any authorized coalition `S` with Lagrange weights at `0`
yields the group public key `pk`, directly via `Shamir.sum_lagrangeWeightAtZero_smul_share_smul`. -/
theorem dkg_sum_lagrange_verificationShares (params : Shamir.Params (ZMod q) Party) (g : G)
    (inps : Party → DKGPartyInput params) {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ l : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) l •
      dkgVerificationShare params g inps l = dkgGroupPublicKey g inps := by
  rw [dkg_groupPublicKey_eq_groupSecret_smul]
  simp_rw [dkgVerificationShare, dkg_signingShare_eq_shamir_sum]
  exact Shamir.sum_lagrangeWeightAtZero_smul_share_smul params
    (∑ j : Party, (inps j).tailCoeffs) (dkgGroupSecret inps) hS g

/-- Threshold secrecy of Protocol 1 / Pedersen DKG (`main.tex:147`): for any unauthorized coalition
`I` (`I.card ≤ params.threshold`) and any honest participant `h` whose tail randomness is sampled
uniformly from `Shamir.Randomness params` (even for arbitrary fixed secrets and polynomials of all
other parties), the joint distribution of `I`'s combined signing shares is uniform on `I → ZMod q`
and independent of the group secret. -/
theorem dkg_unauthorized_view_uniform_of_honest_party [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (h : Party) (secrets : Party → ZMod q) (otherTail : Party → Shamir.Randomness params) :
    (Cslib.Probability.PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun rh (i : I) =>
          ∑ j : Party,
            Shamir.share params (if j = h then rh else otherTail j) (secrets j) i) =
      Cslib.Probability.PMF.uniformOfFintype (I → ZMod q) := by
  let otherSum : I → ZMod q := fun i =>
    ∑ j ∈ Finset.univ.erase h, Shamir.share params (otherTail j) (secrets j) i
  have hfun :
      (fun (rh : Shamir.Randomness params) (i : I) =>
        ∑ j : Party, Shamir.share params (if j = h then rh else otherTail j) (secrets j) i) =
      (Equiv.addRight otherSum) ∘ (fun rh (i : I) => Shamir.share params rh (secrets h) i) := by
    funext rh i
    dsimp only [Function.comp_apply, Equiv.addRight, Equiv.coe_fn_mk, Pi.add_apply, otherSum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hfun, ← PMF.map_comp,
    Shamir.uniformOfFintype_map_restrict_share params I hI (secrets h),
    Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- Concrete counterexample to the literal share-sending index in `main.tex:184`
("sends all participants a share `μ_j := f_j(j)`"): for a 2-of-2 DKG over `𝔽₅` with points
`x₀ = 1, x₁ = 2`, polynomials `f₀(x) = 1 + x` and `f₁(x) = 2 + x`, sending `f₀(x₀) = 2` to
party `1` instead of `f₀(x₁) = 3` fails Feldman verification at `x₁ = 2` and yields combined
shares `(5, 5) = (0, 0)` whose Lagrange reconstruction is `0 ≠ 3 = s₀ + s₁`. -/
theorem dkg_literal_constant_share_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 5) (Fin 2) :=
      { threshold := 1
        threshold_lt_card := by decide
        point := fun i => (i.val + 1 : ZMod 5)
        point_injective := by decide
        point_nonzero := by decide }
    let inp0 : DKGPartyInput params := ⟨1, fun _ => 1, 0⟩
    let inp1 : DKGPartyInput params := ⟨2, fun _ => 1, 0⟩
    let inps : Fin 2 → DKGPartyInput params := Fin.cases inp0 (fun _ => inp1)
    let badShare0 : ZMod 5 := dkgShare params inp0 0
    let badCombined : Fin 2 → ZMod 5 := fun _ => dkgShare params inp0 0 + dkgShare params inp1 1
    ¬dkgShareVerify params (1 : ZMod 5) (dkgCommit (1 : ZMod 5) inp0) 1 badShare0 ∧
      Shamir.reconstruct params Finset.univ (fun i : (Finset.univ : Finset (Fin 2)) =>
        badCombined i.1) ≠ dkgGroupSecret inps := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  let params : Shamir.Params (ZMod 5) (Fin 2) :=
    { threshold := 1
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 5)
      point_injective := by decide
      point_nonzero := by decide }
  let inp0 : DKGPartyInput params := ⟨1, fun _ => 1, 0⟩
  let inp1 : DKGPartyInput params := ⟨2, fun _ => 1, 0⟩
  let inps : Fin 2 → DKGPartyInput params := Fin.cases inp0 (fun _ => inp1)
  have hsh0 : dkgShare params inp0 0 = 2 := by
    rw [dkgShare, shamir_share_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [params, inp0, sharingCoeff_zero, sharingCoeff_succ]
    decide
  have hsh1 : dkgShare params inp1 1 = 4 := by
    rw [dkgShare, shamir_share_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [params, inp1, sharingCoeff_zero, sharingCoeff_succ]
    decide
  refine ⟨?_, ?_⟩
  · rw [dkgShareVerify, feldmanVerify_iff, hsh0, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [dkgCommit_zero, dkgCommit_succ]
    decide
  · have hconst : (fun i : (Finset.univ : Finset (Fin 2)) =>
        dkgShare params inp0 0 + dkgShare params inp1 1) =
        fun i : (Finset.univ : Finset (Fin 2)) =>
          Shamir.share params 0 (1 : ZMod 5) i.1 := by
      funext i
      rw [Shamir.share_zero_randomness, hsh0, hsh1]
      decide
    rw [hconst, Shamir.reconstruct_share_eq_secret params 0 1 (Shamir.authorized_univ params)]
    simp only [dkgGroupSecret, Fin.sum_univ_two]
    decide

end DKG

end Papers.arxiv_2310_04898
