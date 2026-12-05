module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Vicent Pérez-Calabuig,
   Paola Stefanelli, "Set-theoretical solutions of the pentagon equation on Clifford
   semigroups", arXiv:2301.09944v1, https://arxiv.org/abs/2301.09944v1, DOI:
   https://doi.org/10.1007/s00233-024-10421-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09944.Preliminaries

/-!
# Properties of Pentagon Solutions on Clifford Semigroups

This module formalizes Section 2 of `arXiv:2301.09944v1` (Mazzotta, Pérez-Calabuig, and
Stefanelli, *Set-theoretical solutions of the pentagon equation on Clifford semigroups*, lines
303–460):

1. **General inverse-semigroup pentagon identities (Proposition 4,
   )**: bundled identity `prop_properties_theta` on arbitrary inverse
   semigroups, uniting $\theta_a(a^*) = (\theta_{a a^*}(a))^*$,
   $\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^* \in E(S)$, and
   $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$.
2. **Kernel of a solution (Definition 5)**: `cliffordKernel`, consisting of all $a \in S$ such that
   $\theta_e(a) \in E(S)$ whenever $e \in E(S)$ and $e \le a$.
3. **Idempotent preservation and inverse laws (Lemma 6, , and Corollary 7)**:
   $\theta_a(e) \in E(S)$ for $a \le e$, $\theta_{e a}(k) \in E(S)$ for $k \in K$ with
   $e \le a, k$, and for $a \le b$ the semigroup inverse $(\theta_a(b))^* = \theta_{a b}(b^*)$,
   so $\theta_a(b) \in G_{\theta_a(b b^*)}$.
4. **Normality of the kernel (Theorem 8)**: `cliffordKernel θ` is a full, self-conjugate inverse
   subsemigroup (`isNormalSubsemigroup_cliffordKernel` and `cliffordKernelNormal`).
5. **Commutative and cocommutative solutions (Proposition 9)**: complete characterization of
   commutative and cocommutative pentagon solutions on a Clifford semigroup.

## Main declarations

- `prop_properties_theta`: Proposition 4.
- `cliffordKernel`, `mem_cliffordKernel_iff`: Definition 5.
- `theta_mem_idempotents_of_cliffordLE`, `theta_idempotent_mul_mem_idempotents`: Lemma 6.
- `isSemigroupInverse_theta_of_cliffordLE`, `star_theta_eq_of_cliffordLE`,
  `theta_mul_star_eq_of_cliffordLE`, `greenH_theta_of_cliffordLE`: Corollary 7.
- `idempotents_subset_cliffordKernel`, `mul_mem_cliffordKernel`, `star_mem_cliffordKernel`,
  `theta_idempotent_mul_eq_of_mem_cliffordKernel`, `conj_mem_cliffordKernel`,
  `isNormalSubsemigroup_cliffordKernel`, `cliffordKernelNormal`: Theorem 8.
- `clifford_idTheta_star_not_mem_idempotents`: witness for the intermediate-step discrepancy in
  Theorem 8's proof.
- `isCommutative_clifford_iff`, `isCocommutative_clifford_iff`,
  `isCocommutative_clifford_iff_eq_idTheta`: Proposition 9.

## Source correspondence

References `main.tex` (`arXiv:2301.09944v1`, Section 2):
- Proposition 4 (, lines 308–332): `prop_properties_theta`.
- Definition 5 (lines 338–344): `cliffordKernel`.
- Lemma 6 (, lines 350–376): `theta_mem_idempotents_of_cliffordLE`,
  `theta_idempotent_mul_mem_idempotents`.
- Corollary 7 (lines 380–392): `isSemigroupInverse_theta_of_cliffordLE`,
  `star_theta_eq_of_cliffordLE`, `theta_mul_star_eq_of_cliffordLE`, `greenH_theta_of_cliffordLE`.
- Theorem 8 (lines 399–432): `isNormalSubsemigroup_cliffordKernel`, `cliffordKernelNormal`.
- Proposition 9 (lines 447–460): `isCommutative_clifford_iff`, `isCocommutative_clifford_iff`,
  `isCocommutative_clifford_iff_eq_idTheta`.

## Formalization Notes

In `main.tex` (`arXiv:2301.09944v1`, Theorem 8 proof, lines
403–430), the intermediate claim at line 411 that $\theta_e(a^{-1}) \in E(S)$ (and similarly
$\theta_{e a^{-1} k}(a) \in E(S)$ at lines 428–429) cites Lemma 6(1) from $e \le a^{-1}$ rather
than the required $a^{-1} \le e$, and fails in general (see
`clifford_idTheta_star_not_mem_idempotents` on
`Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))` with `idTheta`). The theorem
statement itself remains true unconditionally, proved here via `conj_mem_cliffordKernel`.
-/

@[expose] public section

namespace InverseSemigroup

section CongruencePairs

variable {S : Type*} [InverseSemigroup S]

/-- A subset `K ⊆ S` of an inverse semigroup is a *normal subsemigroup* if it is a full,
self-conjugate inverse subsemigroup. -/
def IsNormalSubsemigroup (K : Set S) : Prop :=
  IsInverseSubsemigroup K ∧ idempotents S ⊆ K ∧ ∀ a : S, ∀ ⦃k : S⦄, k ∈ K → star a * k * a ∈ K

lemma IsNormalSubsemigroup.conj_star_mem {K : Set S} (hK : IsNormalSubsemigroup K)
    (a : S) {k : S} (hk : k ∈ K) : a * k * star a ∈ K := by
  simpa only [star_star] using hK.2.2 (star a) hk

/-- A bundled normal subsemigroup of an inverse semigroup `S`. -/
@[ext] structure NormalSubsemigroup (S : Type*) [InverseSemigroup S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Closure under multiplication. -/
  mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under involution `star`. -/
  star_mem' : ∀ ⦃a : S⦄, a ∈ carrier → star a ∈ carrier
  /-- Containment of all idempotents. -/
  idempotents_subset' : idempotents S ⊆ carrier
  /-- Closure under conjugation $k \mapsto a^* k a$. -/
  conj_mem' : ∀ a : S, ∀ ⦃k : S⦄, k ∈ carrier → star a * k * a ∈ carrier

instance : SetLike (NormalSubsemigroup S) S where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; cases h; rfl

/-- Construct a bundled `NormalSubsemigroup` from a subset satisfying `IsNormalSubsemigroup`. -/
def NormalSubsemigroup.ofSet {K : Set S} (hK : IsNormalSubsemigroup K) : NormalSubsemigroup S where
  carrier := K
  mul_mem' := hK.1.1
  star_mem' := hK.1.2
  idempotents_subset' := hK.2.1
  conj_mem' := hK.2.2

@[simp, grind =]
lemma NormalSubsemigroup.coe_ofSet {K : Set S} (hK : IsNormalSubsemigroup K) :
    (NormalSubsemigroup.ofSet hK : Set S) = K := rfl

lemma NormalSubsemigroup.isNormalSubsemigroup (K : NormalSubsemigroup S) :
    IsNormalSubsemigroup (K : Set S) :=
  ⟨⟨K.mul_mem', K.star_mem'⟩, K.idempotents_subset', K.conj_mem'⟩

/-- Commutative semigroup structure on `Semigroup.IdempotentPoset S` given by multiplication in `S`
(equivalently, binary meet `⊓`). -/
instance instCommSemigroupIdempotentPoset : CommSemigroup (Semigroup.IdempotentPoset S) where
  mul e f := e ⊓ f
  mul_assoc e f g := Semigroup.IdempotentPoset.ext (mul_assoc e.val f.val g.val)
  mul_comm e f := Semigroup.IdempotentPoset.ext (comm_of_idempotent e.isIdempotent f.isIdempotent)

lemma conj_idempotent_mem_idempotents (a : S) {e : S} (he : e ∈ idempotents S) :
    star a * e * a ∈ idempotents S := by
  rw [mem_idempotents_iff]
  have haa : a * star a ∈ idempotents S := mul_star_self_mem_idempotents a
  calc
    (star a * e * a) * (star a * e * a)
        = star a * (e * ((a * star a) * e)) * a := by simp only [mul_assoc]
    _ = star a * (e * (e * (a * star a))) * a := by rw [comm_of_idempotent haa he]
    _ = star a * ((e * e) * (a * star a)) * a := by simp only [mul_assoc]
    _ = star a * (e * (a * star a)) * a := by rw [mem_idempotents_iff.mp he]
    _ = star a * ((a * star a) * e) * a := by rw [comm_of_idempotent he haa]
    _ = (star a * a * star a) * e * a := by simp only [mul_assoc]
    _ = star a * e * a := by rw [star_mul_self_mul_star a]

/-- A pair `(K, τ)` consisting of a subset `K ⊆ S` and a congruence `τ` on `IdempotentPoset S`
is a *congruence pair* (Petrich–Howie) if `K` is a normal subsemigroup, `τ` is normal, and
`(K, τ)` satisfies the two compatibility conditions. -/
def IsCongruencePair (K : Set S) (τ : Con (Semigroup.IdempotentPoset S)) : Prop :=
  IsNormalSubsemigroup K ∧
    (∀ a : S, ∀ e f : Semigroup.IdempotentPoset S, τ e f →
      τ ⟨star a * e.val * a, conj_idempotent_mem_idempotents a e.isIdempotent⟩
        ⟨star a * f.val * a, conj_idempotent_mem_idempotents a f.isIdempotent⟩) ∧
    (∀ a : S, ∀ e : Semigroup.IdempotentPoset S, a * e.val ∈ K →
      τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
    (∀ ⦃k : S⦄, k ∈ K →
      τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩)

theorem isCongruencePair_top_iff {K : Set S} :
    IsCongruencePair K (⊤ : Con (Semigroup.IdempotentPoset S)) ↔
      IsNormalSubsemigroup K ∧
        ∀ a e : S, e ∈ idempotents S → a * e ∈ K → a ∈ K := by
  constructor
  · rintro ⟨hK, -, hcompat, -⟩
    exact ⟨hK, fun a e he hae ↦ hcompat a ⟨e, he⟩ hae trivial⟩
  · rintro ⟨hK, h⟩
    exact ⟨hK, fun _ _ _ _ ↦ trivial, fun a e hae _ ↦ h a e.val e.isIdempotent hae,
      fun _ _ ↦ trivial⟩

/-- A bundled congruence pair `(ker, trace)` on an inverse semigroup `S`. -/
structure CongruencePair (S : Type*) [InverseSemigroup S] where
  /-- The kernel normal subsemigroup. -/
  ker : NormalSubsemigroup S
  /-- The trace congruence on the idempotent semilattice. -/
  trace : Con (Semigroup.IdempotentPoset S)
  /-- Normality of the trace congruence under conjugation. -/
  trace_normal' : ∀ a : S, ∀ e f : Semigroup.IdempotentPoset S, trace e f →
    trace ⟨star a * e.val * a, conj_idempotent_mem_idempotents a e.isIdempotent⟩
      ⟨star a * f.val * a, conj_idempotent_mem_idempotents a f.isIdempotent⟩
  /-- First compatibility axiom. -/
  compat_ker' : ∀ a : S, ∀ e : Semigroup.IdempotentPoset S, a * e.val ∈ (ker : Set S) →
    trace e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ (ker : Set S)
  /-- Second compatibility axiom. -/
  compat_trace' : ∀ ⦃k : S⦄, k ∈ (ker : Set S) →
    trace ⟨k * star k, mul_star_self_mem_idempotents k⟩
      ⟨star k * k, star_mul_self_mem_idempotents k⟩

/-- Construct a `CongruencePair` with universal trace `⊤`. -/
def CongruencePair.ofTopTrace (K : NormalSubsemigroup S)
    (h : ∀ a e : S, e ∈ idempotents S → a * e ∈ (K : Set S) → a ∈ (K : Set S)) :
    CongruencePair S where
  ker := K
  trace := ⊤
  trace_normal' _ _ _ _ := trivial
  compat_ker' a e hae _ := h a e.val e.isIdempotent hae
  compat_trace' _ _ := trivial

lemma conOfPair_trans (P : CongruencePair S) {a b c : S}
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ (P.ker : Set S))
    (hbc_ker : b * star c ∈ (P.ker : Set S)) :
    a * star c ∈ (P.ker : Set S) := by
  let x : S := a * star c
  let e : Semigroup.IdempotentPoset S :=
    ⟨star (star c) * (star b * b) * star c,
      conj_idempotent_mem_idempotents (star c) (star_mul_self_mem_idempotents b)⟩
  have hxe : x * e.val = (a * star b) * (b * star c) := by
    have hcomm := comm_of_idempotent (star_mul_self_mem_idempotents c)
      (star_mul_self_mem_idempotents b)
    calc
      x * e.val = a * ((star c * c) * (star b * b)) * star c := by
            simp only [x, e, star_star, mul_assoc]
      _ = a * ((star b * b) * (star c * c)) * star c := by rw [hcomm]
      _ = a * (star b * b) * (star c * c * star c) := by simp only [mul_assoc]
      _ = (a * star b) * (b * star c) := by
            rw [star_mul_self_mul_star c]; simp only [mul_assoc]
  have hmem : x * e.val ∈ (P.ker : Set S) := hxe ▸ P.ker.mul_mem' hab_ker hbc_ker
  have htr_conj := P.trace_normal' (star c) _ _ (P.trace.symm hab_tr)
  have hxx : (⟨star (star c) * (star a * a) * star c,
      conj_idempotent_mem_idempotents (star c) (star_mul_self_mem_idempotents a)⟩ :
      Semigroup.IdempotentPoset S) =
      ⟨star x * x, star_mul_self_mem_idempotents x⟩ := by
    apply Semigroup.IdempotentPoset.ext
    simp only [x, star_mul, star_star, mul_assoc]
  rw [hxx] at htr_conj
  exact P.compat_ker' x e hmem htr_conj

lemma conOfPair_mul_right (P : CongruencePair S) {a b : S} (c : S)
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ (P.ker : Set S)) :
    P.trace ⟨star (a * c) * (a * c), star_mul_self_mem_idempotents (a * c)⟩
      ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩ ∧
      (a * c) * star (b * c) ∈ (P.ker : Set S) := by
  refine ⟨?_, ?_⟩
  · have htr := P.trace_normal' c _ _ hab_tr
    have ha : (⟨star c * (star a * a) * c,
        conj_idempotent_mem_idempotents c (star_mul_self_mem_idempotents a)⟩ :
        Semigroup.IdempotentPoset S) =
        ⟨star (a * c) * (a * c), star_mul_self_mem_idempotents (a * c)⟩ := by
      apply Semigroup.IdempotentPoset.ext; simp only [star_mul, mul_assoc]
    have hb : (⟨star c * (star b * b) * c,
        conj_idempotent_mem_idempotents c (star_mul_self_mem_idempotents b)⟩ :
        Semigroup.IdempotentPoset S) =
        ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩ := by
      apply Semigroup.IdempotentPoset.ext; simp only [star_mul, mul_assoc]
    rwa [ha, hb] at htr
  · have hidem : a * (c * star c) * star a ∈ idempotents S := by
      simpa only [star_star] using
        conj_idempotent_mem_idempotents (star a) (mul_star_self_mem_idempotents c)
    have heq : (a * c) * star (b * c) = (a * (c * star c) * star a) * (a * star b) := by
      have hcomm := comm_of_idempotent (mul_star_self_mem_idempotents c)
        (star_mul_self_mem_idempotents a)
      calc
        (a * c) * star (b * c) = (a * star a * a) * (c * star c) * star b := by
              rw [mul_star_mul_self a]; simp only [star_mul, mul_assoc]
        _ = a * ((star a * a) * (c * star c)) * star b := by simp only [mul_assoc]
        _ = a * ((c * star c) * (star a * a)) * star b := by rw [← hcomm]
        _ = (a * (c * star c) * star a) * (a * star b) := by simp only [mul_assoc]
    rw [heq]
    exact P.ker.mul_mem' (P.ker.idempotents_subset' hidem) hab_ker

lemma conj_star_idempotent_mem_idempotents (a : S) {e : S} (he : e ∈ idempotents S) :
    a * e * star a ∈ idempotents S := by
  simpa only [star_star] using conj_idempotent_mem_idempotents (star a) he

lemma conOfPair_mul_left (P : CongruencePair S) (c : S) {a b : S}
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ (P.ker : Set S)) :
    P.trace ⟨star (c * a) * (c * a), star_mul_self_mem_idempotents (c * a)⟩
      ⟨star (c * b) * (c * b), star_mul_self_mem_idempotents (c * b)⟩ ∧
      (c * a) * star (c * b) ∈ (P.ker : Set S) := by
  refine ⟨?_, ?_⟩
  · let e : Semigroup.IdempotentPoset S := ⟨star c * c, star_mul_self_mem_idempotents c⟩
    let ea : Semigroup.IdempotentPoset S :=
      ⟨star a * e.val * a, conj_idempotent_mem_idempotents a e.isIdempotent⟩
    let eb : Semigroup.IdempotentPoset S :=
      ⟨star b * e.val * b, conj_idempotent_mem_idempotents b e.isIdempotent⟩
    let abb : Semigroup.IdempotentPoset S :=
      ⟨a * (star b * b) * star a,
        conj_star_idempotent_mem_idempotents a (star_mul_self_mem_idempotents b)⟩
    let bb : Semigroup.IdempotentPoset S := ⟨b * star b, mul_star_self_mem_idempotents b⟩
    let bea : Semigroup.IdempotentPoset S :=
      ⟨b * ea.val * star b, conj_star_idempotent_mem_idempotents b ea.isIdempotent⟩
    have hea_eq : (⟨star (c * a) * (c * a), star_mul_self_mem_idempotents (c * a)⟩ :
        Semigroup.IdempotentPoset S) = ea := by
      apply Semigroup.IdempotentPoset.ext; simp only [ea, e, star_mul, mul_assoc]
    have heb_eq : (⟨star (c * b) * (c * b), star_mul_self_mem_idempotents (c * b)⟩ :
        Semigroup.IdempotentPoset S) = eb := by
      apply Semigroup.IdempotentPoset.ext; simp only [eb, e, star_mul, mul_assoc]
    rw [hea_eq, heb_eq]
    have hA : P.trace abb bb := by
      have hk := P.compat_trace' hab_ker
      have hk1 : (⟨(a * star b) * star (a * star b),
          mul_star_self_mem_idempotents (a * star b)⟩ : Semigroup.IdempotentPoset S) = abb := by
        apply Semigroup.IdempotentPoset.ext; simp only [abb, star_mul, star_star, mul_assoc]
      have hk2 : (⟨star (a * star b) * (a * star b),
          star_mul_self_mem_idempotents (a * star b)⟩ : Semigroup.IdempotentPoset S) =
          ⟨star (star b) * (star a * a) * star b,
            conj_idempotent_mem_idempotents (star b) (star_mul_self_mem_idempotents a)⟩ := by
        apply Semigroup.IdempotentPoset.ext; simp only [star_mul, star_star, mul_assoc]
      rw [hk1, hk2] at hk
      have hnb := P.trace_normal' (star b) _ _ hab_tr
      have hbb : (⟨star (star b) * (star b * b) * star b,
          conj_idempotent_mem_idempotents (star b) (star_mul_self_mem_idempotents b)⟩ :
          Semigroup.IdempotentPoset S) = bb := by
        apply Semigroup.IdempotentPoset.ext
        calc
          star (star b) * (star b * b) * star b = (b * star b * b) * star b := by
                simp only [star_star, mul_assoc]
          _ = b * star b := by rw [mul_star_mul_self b]
      rw [hbb] at hnb
      exact P.trace.trans hk hnb
    have hB := P.trace.mul (P.trace.refl e) hA
    have hk₁_mem : e.val * (a * star b) ∈ (P.ker : Set S) :=
      P.ker.mul_mem' (P.ker.idempotents_subset' e.isIdempotent) hab_ker
    have hk₁ := P.compat_trace' hk₁_mem
    have hk₁_l : (⟨(e.val * (a * star b)) * star (e.val * (a * star b)),
        mul_star_self_mem_idempotents _⟩ : Semigroup.IdempotentPoset S) = e * abb := by
      apply Semigroup.IdempotentPoset.ext
      change (e.val * (a * star b)) * star (e.val * (a * star b)) = e.val * abb.val
      calc
        (e.val * (a * star b)) * star (e.val * (a * star b))
            = e.val * (abb.val * e.val) := by
              rw [star_mul, star_mul, star_star, star_eq_self_of_mem_idempotents e.isIdempotent]
              simp only [abb, mul_assoc]
        _ = (e.val * e.val) * abb.val := by
              rw [comm_of_idempotent abb.isIdempotent e.isIdempotent]; simp only [mul_assoc]
        _ = e.val * abb.val := by rw [mem_idempotents_iff.mp e.isIdempotent]
    have hk₁_r : (⟨star (e.val * (a * star b)) * (e.val * (a * star b)),
        star_mul_self_mem_idempotents _⟩ : Semigroup.IdempotentPoset S) = bea := by
      apply Semigroup.IdempotentPoset.ext
      change star (e.val * (a * star b)) * (e.val * (a * star b)) = b * ea.val * star b
      rw [star_mul, star_mul, star_star, star_eq_self_of_mem_idempotents e.isIdempotent]
      calc
        b * star a * e.val * (e.val * (a * star b))
            = b * star a * (e.val * e.val) * a * star b := by simp only [mul_assoc]
        _ = b * ea.val * star b := by
              rw [mem_idempotents_iff.mp e.isIdempotent]; simp only [ea, mul_assoc]
    rw [hk₁_l, hk₁_r] at hk₁
    have hC := P.trace.trans (P.trace.symm hk₁) hB
    have hD := P.trace_normal' b _ _ hC
    have hD_l : (⟨star b * bea.val * b,
        conj_idempotent_mem_idempotents b bea.isIdempotent⟩ :
        Semigroup.IdempotentPoset S) =
        ea * ⟨star b * b, star_mul_self_mem_idempotents b⟩ := by
      apply Semigroup.IdempotentPoset.ext
      change star b * (b * ea.val * star b) * b = ea.val * (star b * b)
      have hcomm := comm_of_idempotent (star_mul_self_mem_idempotents b) ea.isIdempotent
      calc
        star b * (b * ea.val * star b) * b
            = ((star b * b) * ea.val) * (star b * b) := by simp only [mul_assoc]
        _ = ea.val * ((star b * b) * (star b * b)) := by rw [hcomm]; simp only [mul_assoc]
        _ = ea.val * (star b * b) := by
              rw [mem_idempotents_iff.mp (star_mul_self_mem_idempotents b)]
    have hD_r : (⟨star b * (e * bb).val * b,
        conj_idempotent_mem_idempotents b (e * bb).isIdempotent⟩ :
        Semigroup.IdempotentPoset S) = eb := by
      apply Semigroup.IdempotentPoset.ext
      change star b * (e.val * (b * star b)) * b = star b * e.val * b
      calc
        star b * (e.val * (b * star b)) * b
            = star b * e.val * (b * star b * b) := by simp only [mul_assoc]
        _ = star b * e.val * b := by rw [mul_star_mul_self b]
    rw [hD_l, hD_r] at hD
    have hE := P.trace.mul (P.trace.refl ea) hab_tr
    have hE_l : ea * ⟨star a * a, star_mul_self_mem_idempotents a⟩ = ea := by
      apply Semigroup.IdempotentPoset.ext
      change ea.val * (star a * a) = ea.val
      calc
        (star a * e.val * a) * (star a * a)
            = star a * e.val * (a * star a * a) := by simp only [mul_assoc]
        _ = star a * e.val * a := by rw [mul_star_mul_self a]
    rw [hE_l] at hE
    exact P.trace.trans hE hD
  · have heq : (c * a) * star (c * b) = c * (a * star b) * star c := by
      simp only [star_mul, mul_assoc]
    rw [heq]
    exact P.ker.isNormalSubsemigroup.conj_star_mem c hab_ker

/-- The multiplicative congruence on `S` induced by a congruence pair `P`. -/
def conOfPair (P : CongruencePair S) : Con S where
  r a b :=
    P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧
      a * star b ∈ (P.ker : Set S)
  iseqv :=
    { refl := fun a ↦ ⟨P.trace.refl _, P.ker.idempotents_subset' (mul_star_self_mem_idempotents a)⟩
      symm := fun {a b} h ↦
        ⟨P.trace.symm h.1, by
          have hs : star (a * star b) ∈ (P.ker : Set S) := P.ker.star_mem' h.2
          simpa only [star_mul, star_star] using hs⟩
      trans := fun {_ _ _} hab hbc ↦
        ⟨P.trace.trans hab.1 hbc.1, conOfPair_trans P hab.1 hab.2 hbc.2⟩ }
  mul' := fun {a₁ a₂ b₁ b₂} h₁ h₂ ↦ by
    have hr := conOfPair_mul_right P b₁ h₁.1 h₁.2
    have hl := conOfPair_mul_left P a₂ h₂.1 h₂.2
    exact ⟨P.trace.trans hr.1 hl.1, conOfPair_trans P hr.1 hr.2 hl.2⟩

theorem conOfPair_rel (P : CongruencePair S) {a b : S} :
    conOfPair P a b ↔
      P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
        ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧
        a * star b ∈ (P.ker : Set S) := Iff.rfl

theorem isGroupCongruence_conOfPair_iff [Nonempty S] (P : CongruencePair S) :
    (conOfPair P).IsGroupCongruence ↔ P.trace = ⊤ := by
  rw [isGroupCongruence_iff_forall_idempotent_rel]
  constructor
  · intro h
    ext e f
    have hef := h e.val e.isIdempotent f.val f.isIdempotent
    have htr := ((conOfPair_rel P).mp hef).1
    have he_eq : (⟨star e.val * e.val, star_mul_self_mem_idempotents e.val⟩ :
        Semigroup.IdempotentPoset S) = e := by
      apply Semigroup.IdempotentPoset.ext
      change star e.val * e.val = e.val
      rw [star_eq_self_of_mem_idempotents e.isIdempotent, mem_idempotents_iff.mp e.isIdempotent]
    have hf_eq : (⟨star f.val * f.val, star_mul_self_mem_idempotents f.val⟩ :
        Semigroup.IdempotentPoset S) = f := by
      apply Semigroup.IdempotentPoset.ext
      change star f.val * f.val = f.val
      rw [star_eq_self_of_mem_idempotents f.isIdempotent, mem_idempotents_iff.mp f.isIdempotent]
    rw [he_eq, hf_eq] at htr
    exact ⟨fun _ ↦ trivial, fun _ ↦ htr⟩
  · intro htop e he f hf
    refine (conOfPair_rel P).mpr ⟨by rw [htop]; trivial, ?_⟩
    rw [star_eq_self_of_mem_idempotents hf]
    exact P.ker.idempotents_subset' (mul_mem_idempotents he hf)

end CongruencePairs

end InverseSemigroup

namespace Papers.arxiv_2301_09944

open PentagonEquation

/-! ### 1. Proposition 4 and Kernel (Definition 5) -/

section Prop4AndKernel

/-- Combined inverse-semigroup pentagon identities: on any inverse semigroup `S` (not necessarily
Clifford), every `IsSemigroupPentagon θ` satisfies
(1) $\theta_a(a^*) = (\theta_{a a^*}(a))^*$,
(2) $\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^* \in E(S)$, and
(3) $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$. -/
theorem prop_properties_theta {S : Type*} [InverseSemigroup S]
    {θ : S → S → S} (hθ : IsSemigroupPentagon θ) (a : S) :
    θ a (star a) = star (θ (a * star a) a) ∧
      (θ a (star a * a) = θ a (star a) * star (θ a (star a)) ∧
        θ a (star a * a) ∈ InverseSemigroup.idempotents S) ∧
      θ (a * star a) = θ (θ (star a) (a * star a)) ∘ θ (star a) :=
  ⟨hθ.theta_star_self a,
    ⟨hθ.theta_star_mul_self_eq a, hθ.theta_star_mul_self_mem_idempotents a⟩,
    hθ.theta_mul_star_self_eq_comp a⟩

/-- The *kernel* $K = \{a \in S \mid \forall e \in E(S),\; e \le a \implies \theta_e(a) \in E(S)\}$
of a semigroup pentagon family $\theta$ on an inverse semigroup `S`. -/
def cliffordKernel {S : Type*} [InverseSemigroup S] (θ : S → S → S) : Set S :=
  {a : S | ∀ e ∈ InverseSemigroup.idempotents S, cliffordLE e a →
    θ e a ∈ InverseSemigroup.idempotents S}

/-- Definitional unfolding of `cliffordKernel`. -/
lemma cliffordKernel_def {S : Type*} [InverseSemigroup S] (θ : S → S → S) :
    cliffordKernel θ =
      {a : S | ∀ e ∈ InverseSemigroup.idempotents S, cliffordLE e a →
        θ e a ∈ InverseSemigroup.idempotents S} := rfl

/-- Membership characterization for `cliffordKernel`. -/
@[simp, grind =]
theorem mem_cliffordKernel_iff {S : Type*} [InverseSemigroup S] {θ : S → S → S} {a : S} :
    a ∈ cliffordKernel θ ↔
      ∀ e ∈ InverseSemigroup.idempotents S, cliffordLE e a →
        θ e a ∈ InverseSemigroup.idempotents S := Iff.rfl

end Prop4AndKernel

/-! ### 2. Lemma 6 and Corollary 7 -/

section Lemma6AndCorollary7

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- On a Clifford semigroup `S`, if $e \in E(S)$ and $a \le e$, then $\theta_a(e) \in E(S)$. -/
theorem theta_mem_idempotents_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a e : S} (he : e ∈ InverseSemigroup.idempotents S) (hle : cliffordLE a e) :
    θ a e ∈ InverseSemigroup.idempotents S := by
  have hae : a * e = a := (mul_idempotent_of_cliffordLE hC he hle).1
  have hee : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  have hp1 := hθ.theta_mul a e e
  rw [hae, hee] at hp1
  exact InverseSemigroup.mem_idempotents_iff.mpr hp1

/-- On a Clifford semigroup `S`, if $k \in K$, $e \in E(S)$, $e \le a$, and $e \le k$, then
$\theta_{e a}(k) \in E(S)$. -/
theorem theta_idempotent_mul_mem_idempotents
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a k e : S} (hk : k ∈ cliffordKernel θ) (he : e ∈ InverseSemigroup.idempotents S)
    (hea : cliffordLE e a) (hek : cliffordLE e k) :
    θ (e * a) k ∈ InverseSemigroup.idempotents S := by
  have hθek : θ e k ∈ InverseSemigroup.idempotents S := hk e he hek
  have hstar_a_mul : star a * (e * a) = e := by
    rw [← mul_assoc, ← hC e he (star a), mul_assoc, ← hC.mul_star_eq_star_mul a]
    exact (cliffordLE_idempotent_left_iff he).mp hea
  have hp2 : θ (e * a) k = θ (θ (star a) (e * a)) (θ e k) := by
    have h := hθ.theta_theta (star a) (e * a) k
    rw [hstar_a_mul] at h
    exact h.symm
  have hea_k : (e * a) * (k * star k) = e * a := by
    have hek' : e * (k * star k) = e := (cliffordLE_idempotent_left_iff he).mp hek
    calc
      (e * a) * (k * star k) = e * (a * (k * star k)) := mul_assoc _ _ _
      _ = e * ((k * star k) * a) := by
            rw [hC (k * star k) (InverseSemigroup.mul_star_self_mem_idempotents k) a]
      _ = (e * (k * star k)) * a := (mul_assoc _ _ _).symm
      _ = e * a := by rw [hek']
  have hle_eq :
      θ (star a) (e * a) = (θ (star a) (e * a) * θ (e * k) (star k)) * θ e k := by
    calc
      θ (star a) (e * a) = θ (star a) ((e * a) * (k * star k)) := by rw [hea_k]
      _ = θ (star a) (e * a) * θ (star a * (e * a)) (k * star k) :=
            (hθ.theta_mul (star a) (e * a) (k * star k)).symm
      _ = θ (star a) (e * a) * θ e (k * star k) := by rw [hstar_a_mul]
      _ = θ (star a) (e * a) * (θ e k * θ (e * k) (star k)) := by
            rw [hθ.theta_mul e k (star k)]
      _ = (θ (star a) (e * a) * θ e k) * θ (e * k) (star k) := (mul_assoc _ _ _).symm
      _ = (θ e k * θ (star a) (e * a)) * θ (e * k) (star k) := by
            rw [hC (θ e k) hθek (θ (star a) (e * a))]
      _ = θ e k * (θ (star a) (e * a) * θ (e * k) (star k)) := mul_assoc _ _ _
      _ = (θ (star a) (e * a) * θ (e * k) (star k)) * θ e k :=
            hC (θ e k) hθek _
  have hle : cliffordLE (θ (star a) (e * a)) (θ e k) :=
    (cliffordLE_iff_exists_mul hC).mpr ⟨_, Or.inl hle_eq⟩
  rw [hp2]
  exact theta_mem_idempotents_of_cliffordLE hC hθ hθek hle

/-- On a Clifford semigroup `S`, if $a \le b$, then $\theta_{a b}(b^*)$ is the semigroup inverse
of $\theta_a(b)$. -/
theorem isSemigroupInverse_theta_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a b : S} (hle : cliffordLE a b) :
    IsSemigroupInverse (θ a b) (θ (a * b) (star b)) := by
  have hle_bb : cliffordLE a (b * star b) :=
    (cliffordLE_mul_star_self_right a b).mpr hle
  have habb : a * (b * star b) = a :=
    (mul_idempotent_of_cliffordLE hC (InverseSemigroup.mul_star_self_mem_idempotents b) hle_bb).1
  have hab_star : a * b * star b = a := (mul_assoc a b (star b)).trans habb
  rw [isSemigroupInverse_iff]
  refine ⟨?_, ?_⟩
  · calc
      θ a b * θ (a * b) (star b) * θ a b
          = θ a (b * star b) * θ (a * b * star b) b := by rw [hθ.theta_mul a b (star b), hab_star]
      _ = θ a (b * star b) * θ (a * (b * star b)) b := by rw [mul_assoc]
      _ = θ a ((b * star b) * b) := hθ.theta_mul a (b * star b) b
      _ = θ a b := by rw [InverseSemigroup.mul_star_mul_self b]
  · calc
      θ (a * b) (star b) * θ a b * θ (a * b) (star b)
          = θ (a * b) (star b) * θ (a * b * star b) b * θ (a * b) (star b) := by rw [hab_star]
      _ = θ (a * b) (star b * b) * θ ((a * b) * (star b * b)) (star b) := by
            rw [hθ.theta_mul (a * b) (star b) b, mul_assoc a b (star b * b),
              ← mul_assoc b (star b) b, InverseSemigroup.mul_star_mul_self b]
      _ = θ (a * b) ((star b * b) * star b) := hθ.theta_mul (a * b) (star b * b) (star b)
      _ = θ (a * b) (star b) := by rw [InverseSemigroup.star_mul_self_mul_star b]

/-- On a Clifford semigroup `S`, if $a \le b$, then $(\theta_a(b))^* = \theta_{a b}(b^*)$. -/
theorem star_theta_eq_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a b : S} (hle : cliffordLE a b) :
    star (θ a b) = θ (a * b) (star b) :=
  ((InverseSemigroup.isSemigroupInverse_iff_eq_star (θ a b) (θ (a * b) (star b))).mp
    (isSemigroupInverse_theta_of_cliffordLE hC hθ hle)).symm

/-- On a Clifford semigroup `S`, if $a \le b$, then
$\theta_a(b b^*) = \theta_a(b) (\theta_a(b))^*$. -/
theorem theta_mul_star_eq_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a b : S} (hle : cliffordLE a b) :
    θ a (b * star b) = θ a b * star (θ a b) := by
  rw [star_theta_eq_of_cliffordLE hC hθ hle, hθ.theta_mul a b (star b)]

/-- On a Clifford semigroup `S`, if $a \le b$, then $\theta_a(b) \in G_{\theta_a(b b^*)}$. -/
theorem greenH_theta_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {a b : S} (hle : cliffordLE a b) :
    Semigroup.GreenH (θ a b) (θ a (b * star b)) := by
  have he : θ a (b * star b) ∈ InverseSemigroup.idempotents S :=
    theta_mem_idempotents_of_cliffordLE hC hθ (InverseSemigroup.mul_star_self_mem_idempotents b)
      ((cliffordLE_mul_star_self_right a b).mpr hle)
  exact (greenH_idempotent_iff hC ⟨θ a (b * star b), he⟩).mpr
    (theta_mul_star_eq_of_cliffordLE hC hθ hle).symm

end Lemma6AndCorollary7

/-! ### 3. Theorem 8: Normality of the Kernel -/

section Theorem8KernelNormal

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- Every idempotent of a Clifford semigroup `S` lies in `cliffordKernel θ`. -/
theorem idempotents_subset_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) :
    InverseSemigroup.idempotents S ⊆ cliffordKernel θ :=
  fun _ hk _ _ hek ↦ theta_mem_idempotents_of_cliffordLE hC hθ hk hek

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under multiplication. -/
theorem mul_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {k h : S} (hk : k ∈ cliffordKernel θ) (hh : h ∈ cliffordKernel θ) :
    k * h ∈ cliffordKernel θ := by
  intro e he hekh
  obtain ⟨hek, heh⟩ := (cliffordLE_mul_iff hC).mp hekh
  rw [← hθ.theta_mul e k h]
  exact InverseSemigroup.mul_mem_idempotents (hk e he hek)
    (theta_idempotent_mul_mem_idempotents hC hθ hh he hek heh)

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under `star`. -/
theorem star_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {k : S} (hk : k ∈ cliffordKernel θ) : star k ∈ cliffordKernel θ := by
  intro e he hek_star
  have hek : cliffordLE e k := (cliffordLE_star_right hC e k).mp hek_star
  have he_kk : cliffordLE e (star k * k) := by
    rw [← hC.mul_star_eq_star_mul k]
    exact (cliffordLE_mul_star_self_right e k).mpr hek
  let g : S := θ e (star k * k)
  have hg : g ∈ InverseSemigroup.idempotents S :=
    theta_mem_idempotents_of_cliffordLE hC hθ (InverseSemigroup.star_mul_self_mem_idempotents k)
      he_kk
  have hg_eq : g = θ e (star k) * star (θ e (star k)) := by
    simpa only [g, star_star] using theta_mul_star_eq_of_cliffordLE hC hθ hek_star
  have hθ_mul_g : θ e (star k) * g = θ e (star k) := by
    rw [← hC g hg (θ e (star k)), hg_eq, InverseSemigroup.mul_star_mul_self]
  let f : S := θ (e * star k) k
  have hf : f ∈ InverseSemigroup.idempotents S :=
    theta_idempotent_mul_mem_idempotents hC hθ hk he hek_star hek
  have hθ_mul_f : θ e (star k) * f = g := hθ.theta_mul e (star k) k
  have hgf : g * f = g := by
    calc
      g * f = (θ e (star k) * f) * f := by rw [hθ_mul_f]
      _ = θ e (star k) * (f * f) := mul_assoc _ _ _
      _ = θ e (star k) * f := by rw [InverseSemigroup.mem_idempotents_iff.mp hf]
      _ = g := hθ_mul_f
  have hθ_eq_g : θ e (star k) = g := by
    calc
      θ e (star k) = θ e (star k) * g := hθ_mul_g.symm
      _ = θ e (star k) * (g * f) := by rw [hgf]
      _ = (θ e (star k) * g) * f := (mul_assoc _ _ _).symm
      _ = θ e (star k) * f := by rw [hθ_mul_g]
      _ = g := hθ_mul_f
  exact hθ_eq_g ▸ hg

/-- Left-idempotent absorption for $\theta$ on kernel elements: if $k \in K$, $e \in E(S)$, and
$e \le k$, then $\theta_{e k} = \theta_e$. -/
theorem theta_idempotent_mul_eq_of_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    {k e : S} (hk : k ∈ cliffordKernel θ) (he : e ∈ InverseSemigroup.idempotents S)
    (hek : cliffordLE e k) : θ (e * k) = θ e := by
  have he_ker : e ∈ cliffordKernel θ := idempotents_subset_cliffordKernel hC hθ he
  have hek_ker : e * k ∈ cliffordKernel θ := mul_mem_cliffordKernel hC hθ he_ker hk
  have hesk_ker : e * star k ∈ cliffordKernel θ :=
    mul_mem_cliffordKernel hC hθ he_ker (star_mem_cliffordKernel hC hθ hk)
  have he_prod : (e * star k) * (e * k) = e := by
    calc
      (e * star k) * (e * k) = e * ((star k * e) * k) := by simp only [mul_assoc]
      _ = e * ((e * star k) * k) := by rw [hC e he (star k)]
      _ = (e * e) * (star k * k) := by simp only [mul_assoc]
      _ = e * (k * star k) := by
            rw [InverseSemigroup.mem_idempotents_iff.mp he, hC.mul_star_eq_star_mul k]
      _ = e := (cliffordLE_idempotent_left_iff he).mp hek
  have hesk_mul_star : (e * star k) * star (e * star k) = e := by
    rw [hC.mul_star_mul e (star k), InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he, star_star, ← hC.mul_star_eq_star_mul k]
    exact (cliffordLE_idempotent_left_iff he).mp hek
  have hek_mul_star : (e * k) * star (e * k) = e := by
    rw [hC.mul_star_mul e k, InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]
    exact (cliffordLE_idempotent_left_iff he).mp hek
  have hle_esk : cliffordLE e (e * star k) := by
    rw [cliffordLE_idempotent_left_iff he, hesk_mul_star,
      InverseSemigroup.mem_idempotents_iff.mp he]
  have hle_ek : cliffordLE e (e * k) := by
    rw [cliffordLE_idempotent_left_iff he, hek_mul_star,
      InverseSemigroup.mem_idempotents_iff.mp he]
  have hθe_esk_idem : θ e (e * star k) ∈ InverseSemigroup.idempotents S :=
    hesk_ker e he hle_esk
  have hθe_esk_eq : θ e (e * star k) = θ e e := by
    have hms := theta_mul_star_eq_of_cliffordLE hC hθ hle_esk
    rw [hesk_mul_star, InverseSemigroup.star_eq_self_of_mem_idempotents hθe_esk_idem,
      InverseSemigroup.mem_idempotents_iff.mp hθe_esk_idem] at hms
    exact hms.symm
  have hθesk_ek_idem : θ (e * star k) (e * k) ∈ InverseSemigroup.idempotents S :=
    theta_idempotent_mul_mem_idempotents hC hθ hek_ker he
      ((cliffordLE_star_right hC e k).mpr hek) hle_ek
  have hθee_idem : θ e e ∈ InverseSemigroup.idempotents S :=
    theta_mem_idempotents_of_cliffordLE hC hθ he (cliffordLE_refl e)
  have h1 : θ e e * θ (e * star k) (e * k) = θ e e := by
    have hp := hθ.theta_mul e (e * star k) (e * k)
    have he_esq : e * (e * star k) = e * star k := by
      rw [← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
    rwa [he_esq, hθe_esk_eq, he_prod] at hp
  have h2 : θ (e * star k) (e * k) * θ e e = θ (e * star k) (e * k) := by
    have hp := hθ.theta_mul (e * star k) (e * k) e
    have hek_e : (e * k) * e = e * k := by
      rw [mul_assoc, ← hC e he k, ← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
    rwa [he_prod, hek_e] at hp
  have h_eq : θ (e * star k) (e * k) = θ e e := by
    rw [← h2, InverseSemigroup.comm_of_idempotent hθesk_ek_idem hθee_idem, h1]
  funext c
  have hp_left := hθ.theta_theta (e * star k) (e * k) c
  rw [h_eq, he_prod] at hp_left
  have hp_right := hθ.theta_theta e e c
  rw [InverseSemigroup.mem_idempotents_iff.mp he] at hp_right
  exact hp_left.symm.trans hp_right

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under conjugation
`star a * k * a`. -/
theorem conj_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ)
    (a : S) {k : S} (hk : k ∈ cliffordKernel θ) : star a * k * a ∈ cliffordKernel θ := by
  intro e he he_conj
  have hconj_star :
      (star a * k * a) * star (star a * k * a) = (a * star a) * (k * star k) := by
    rw [hC.mul_star_mul (star a * k) a, hC.mul_star_mul (star a) k, star_star,
      ← hC.mul_star_eq_star_mul a, mul_assoc (a * star a) (k * star k) (a * star a),
      InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents k)
        (InverseSemigroup.mul_star_self_mem_idempotents a),
      ← mul_assoc (a * star a) (a * star a) (k * star k),
      InverseSemigroup.mem_idempotents_iff.mp (InverseSemigroup.mul_star_self_mem_idempotents a)]
  have he_ak : cliffordLE e (a * k) := by
    rw [cliffordLE_idempotent_left_iff he, hC.mul_star_mul a k]
    simpa only [cliffordLE_idempotent_left_iff he, hconj_star] using he_conj
  obtain ⟨hea, hek⟩ := (cliffordLE_mul_iff hC).mp he_ak
  have he_conj_inv : (star a * k * a) * (star a * star k * a * e) = e := by
    calc
      (star a * k * a) * (star a * star k * a * e)
          = ((star a * k * a) * star (star a * k * a)) * e := by
            simp only [star_mul, star_star, mul_assoc]
      _ = ((a * star a) * (k * star k)) * e := by rw [hconj_star]
      _ = e * ((a * star a) * (k * star k)) :=
            InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.mul_mem_idempotents
                (InverseSemigroup.mul_star_self_mem_idempotents a)
                (InverseSemigroup.mul_star_self_mem_idempotents k)) he
      _ = e := by
            rw [← hconj_star]
            exact (cliffordLE_idempotent_left_iff he).mp he_conj
  have hea_mul_star : (e * a) * star (e * a) = e := by
    rw [hC.mul_star_mul e a, InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]
    exact (cliffordLE_idempotent_left_iff he).mp hea
  have hle_ea_e : cliffordLE (e * a) e := by
    rw [cliffordLE_iff, hea_mul_star,
      InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he,
      InverseSemigroup.mem_idempotents_iff.mp he]
  let f₁ : S := θ (e * a) e
  have hf₁ : f₁ ∈ InverseSemigroup.idempotents S :=
    theta_mem_idempotents_of_cliffordLE hC hθ he hle_ea_e
  have hea_e : (e * a) * e = e * a := by
    rw [mul_assoc, ← hC e he a, ← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
  have hp2 : θ e (star a * k * a) = θ f₁ (θ (e * a) (star a * k * a)) := by
    have hp := hθ.theta_theta (e * a) e (star a * k * a)
    rw [hea_e] at hp
    exact hp.symm
  have hθea_conj_eq :
      θ (e * a) (star a * k * a) = θ e k * (star (θ e a) * θ e a) := by
    have hea_star_a : (e * a) * star a = e := by
      rw [mul_assoc]
      exact (cliffordLE_idempotent_left_iff he).mp hea
    have hθek : θ e k ∈ InverseSemigroup.idempotents S := hk e he hek
    calc
      θ (e * a) (star a * k * a)
          = θ (e * a) (star a * (k * a)) := by rw [mul_assoc]
      _ = θ (e * a) (star a) * θ ((e * a) * star a) (k * a) :=
            (hθ.theta_mul (e * a) (star a) (k * a)).symm
      _ = θ (e * a) (star a) * (θ e k * θ (e * k) a) := by
            rw [hea_star_a, hθ.theta_mul e k a]
      _ = star (θ e a) * (θ e k * θ e a) := by
            rw [← star_theta_eq_of_cliffordLE hC hθ hea,
              theta_idempotent_mul_eq_of_mem_cliffordKernel hC hθ hk he hek]
      _ = (star (θ e a) * θ e k) * θ e a := (mul_assoc _ _ _).symm
      _ = (θ e k * star (θ e a)) * θ e a := by rw [hC (θ e k) hθek (star (θ e a))]
      _ = θ e k * (star (θ e a) * θ e a) := mul_assoc _ _ _
  have hθea_conj_idem : θ (e * a) (star a * k * a) ∈ InverseSemigroup.idempotents S := by
    rw [hθea_conj_eq]
    exact InverseSemigroup.mul_mem_idempotents (hk e he hek)
      (InverseSemigroup.star_mul_self_mem_idempotents (θ e a))
  have hf₁_le : cliffordLE f₁ (θ (e * a) (star a * k * a)) := by
    have hp1 :
        θ (e * a) (star a * k * a) *
            θ ((e * a) * (star a * k * a)) (star a * star k * a * e) = f₁ := by
      simpa only [f₁, he_conj_inv] using
        hθ.theta_mul (e * a) (star a * k * a) (star a * star k * a * e)
    exact (cliffordLE_iff_exists_mul hC).mpr ⟨_, Or.inr hp1.symm⟩
  rw [hp2]
  exact theta_mem_idempotents_of_cliffordLE hC hθ hθea_conj_idem hf₁_le

/-- On any Clifford semigroup `S`, `cliffordKernel θ` is a normal inverse subsemigroup of `S`. -/
theorem isNormalSubsemigroup_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) :
    InverseSemigroup.IsNormalSubsemigroup (cliffordKernel θ) :=
  ⟨⟨fun _ _ hk hh ↦ mul_mem_cliffordKernel hC hθ hk hh,
      fun _ hk ↦ star_mem_cliffordKernel hC hθ hk⟩,
    idempotents_subset_cliffordKernel hC hθ,
    fun a _ hk ↦ conj_mem_cliffordKernel hC hθ a hk⟩

/-- Bundled normal inverse subsemigroup `cliffordKernelNormal` associated to a semigroup pentagon
solution on a Clifford semigroup `S`. -/
def cliffordKernelNormal
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) :
    InverseSemigroup.NormalSubsemigroup S :=
  InverseSemigroup.NormalSubsemigroup.ofSet (isNormalSubsemigroup_cliffordKernel hC hθ)

/-- Underlying carrier set of `cliffordKernelNormal`. -/
@[simp, grind =]
lemma coe_cliffordKernelNormal
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) :
    (cliffordKernelNormal hC hθ : Set S) = cliffordKernel θ := rfl

/-- Membership in `cliffordKernelNormal`. -/
@[simp, grind =]
lemma mem_cliffordKernelNormal_iff
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) {a : S} :
    a ∈ cliffordKernelNormal hC hθ ↔ a ∈ cliffordKernel θ := Iff.rfl

/-- Concrete witness on `Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))` with
`θ = idTheta S`, `e = 1`, `a = ⟨Multiplicative.ofAdd 1⟩`, and `k = 1`: `k ∈ cliffordKernel θ` and
`cliffordLE e (star a * k * a)` hold, while `θ e (star a) ∉ idempotents S`. -/
theorem clifford_idTheta_star_not_mem_idempotents :
    let S := Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))
    let θ : S → S → S := idTheta S
    let e : S := 1
    let a : S := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
    let k : S := 1
    Semigroup.IsCliffordSemigroup S ∧ IsSemigroupPentagon θ ∧
      e ∈ InverseSemigroup.idempotents S ∧ k ∈ cliffordKernel θ ∧
      cliffordLE e (star a * k * a) ∧
      θ e (star a) ∉ InverseSemigroup.idempotents S := by
  let S := Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))
  let θ : S → S → S := idTheta S
  let e : S := 1
  let a : S := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
  let k : S := 1
  refine ⟨Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup _,
    isSemigroupPentagon_idTheta, ?_, ?_, ?_, ?_⟩
  · exact InverseSemigroup.mem_idempotents_iff.mpr (mul_one (1 : S))
  · intro u _ _
    simpa only [θ, idTheta_apply, k] using
      InverseSemigroup.mem_idempotents_iff.mpr (mul_one (1 : S))
  · have hconj : star a * k * a = (1 : S) := by
      change a⁻¹ * (1 : S) * a = 1
      rw [mul_one, inv_mul_cancel]
    rw [hconj]
  · intro hidem
    have hmul := InverseSemigroup.mem_idempotents_iff.mp hidem
    have hstar : star a = a := by
      apply Semigroup.GroupAsInverseSemigroup.ext
      change (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2)
      exact Multiplicative.toAdd.injective (by decide)
    change star a * star a = star a at hmul
    rw [hstar] at hmul
    have h2 : (a * a).val = Multiplicative.ofAdd ((1 : ZMod 2) + 1) := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) = 1 := by
      have haa : (a * a).val = a.val := congrArg Semigroup.GroupAsInverseSemigroup.val hmul
      rw [h2, h11] at haa
      exact Multiplicative.ofAdd.injective haa
    exact absurd h01 (by decide)

end Theorem8KernelNormal

/-! ### 4. Proposition 9: Commutative and Cocommutative Solutions -/

section Proposition9CommCocomm

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- On a Clifford semigroup `S`, a pentagon solution `ofSemigroup θ` is commutative if and only if
`S` is commutative and $\theta_a = \gamma$ for every $a \in S$, for a single idempotent semigroup
endomorphism $\gamma : S \to_{\mathrm{n}*} S$. -/
theorem isCommutative_clifford_iff
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsSemigroupPentagon θ) :
    YangBaxter.IsCommutative (ofSemigroup θ) ↔
      (∀ a b : S, a * b = b * a) ∧
        ∃ γ : S →ₙ* S, (∀ x : S, γ (γ x) = γ x) ∧ ∀ a : S, θ a = γ := by
  classical
  rw [isCommutative_ofSemigroup_iff]
  constructor
  · rintro ⟨hc1, hc2⟩
    have hmul_comm : ∀ b c : S, b * c = c * b := fun b c ↦ by
      have hc := hc1 (c * star c) b c
      rw [InverseSemigroup.mul_star_mul_self c,
        hC (c * star c) (InverseSemigroup.mul_star_self_mem_idempotents c) b,
        mul_assoc b (c * star c) c, InverseSemigroup.mul_star_mul_self c] at hc
      exact hc.symm
    have hθ_const : ∀ a b : S, θ a = θ b := fun a b ↦ by
      calc
        θ a = θ (a * b) := hc2 a b
        _ = θ (b * a) := by rw [hmul_comm a b]
        _ = θ b := (hc2 b a).symm
    refine ⟨hmul_comm, ?_⟩
    rcases isEmpty_or_nonempty S with hemp | ⟨⟨a₀⟩⟩
    · exact ⟨⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩,
        fun x ↦ isEmptyElim x, fun a ↦ isEmptyElim a⟩
    · refine ⟨⟨θ a₀, fun x y ↦ ?_⟩, fun x ↦ ?_, fun a ↦ hθ_const a a₀⟩
      · have hp1 := hθ.theta_mul a₀ x y
        rw [hθ_const (a₀ * x) a₀] at hp1
        exact hp1.symm
      · have hp2 := hθ.theta_theta a₀ a₀ x
        change θ a₀ (θ a₀ x) = θ a₀ x
        rwa [hθ_const (θ a₀ a₀) a₀, hθ_const (a₀ * a₀) a₀] at hp2
  · rintro ⟨hmul_comm, γ, -, hθ_eq⟩
    refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_⟩
    · rw [mul_assoc, hmul_comm c b, mul_assoc]
    · rw [hθ_eq a, hθ_eq (a * b)]

/-- On a Clifford semigroup `S`, `ofSemigroup θ` is cocommutative if and only if $\theta_a(b) = b$
for all $a, b \in S$ (holding in particular for every semigroup pentagon solution on `S`). -/
theorem isCocommutative_clifford_iff
    (hC : Semigroup.IsCliffordSemigroup S) (θ : S → S → S) :
    YangBaxter.IsCocommutative (ofSemigroup θ) ↔ ∀ a b : S, θ a b = b := by
  rw [isCocommutative_ofSemigroup_iff]
  constructor
  · rintro ⟨hcc1, -⟩ b c
    have h1 : (c * star c) * θ b c = c := by
      simpa only [InverseSemigroup.mul_star_mul_self c] using hcc1 (c * star c) b c
    let e₀ : S := θ b c * star (θ b c)
    have he₀ : e₀ ∈ InverseSemigroup.idempotents S :=
      InverseSemigroup.mul_star_self_mem_idempotents (θ b c)
    have hle1 : (c * star c) * e₀ = c * star c := by
      have hcc := congrArg (fun x ↦ x * star x) h1
      rw [hC.mul_star_mul (c * star c) (θ b c)] at hcc
      have hcc_idem := InverseSemigroup.mul_star_self_mem_idempotents c
      rw [InverseSemigroup.star_eq_self_of_mem_idempotents hcc_idem,
        InverseSemigroup.mem_idempotents_iff.mp hcc_idem] at hcc
      exact hcc
    have hθ_eq : θ b c = e₀ * c := by
      have h2 := hcc1 e₀ b c
      have he₀_mul : e₀ * θ b c = θ b c := InverseSemigroup.mul_star_mul_self (θ b c)
      rwa [he₀_mul] at h2
    have hle2 : e₀ * (c * star c) = e₀ := by
      have h := congrArg (fun x ↦ x * star x) hθ_eq
      rw [hC.mul_star_mul e₀ c, InverseSemigroup.star_eq_self_of_mem_idempotents he₀,
        InverseSemigroup.mem_idempotents_iff.mp he₀] at h
      exact h.symm
    have he₀_eq : e₀ = c * star c := by
      rw [← hle2,
        InverseSemigroup.comm_of_idempotent he₀ (InverseSemigroup.mul_star_self_mem_idempotents c),
        hle1]
    rw [hθ_eq, he₀_eq, InverseSemigroup.mul_star_mul_self c]
  · intro h
    have hθ_id : θ = idTheta S := funext fun a ↦ funext fun b ↦ h a b
    rw [hθ_id]
    exact (isCocommutative_ofSemigroup_iff (idTheta S)).mp isCocommutative_ofSemigroup_idTheta

/-- On a Clifford semigroup `S`, `ofSemigroup θ` is cocommutative if and only if it equals
`ofSemigroup (idTheta S)` ($\mathcal{I}(a, b) = (a b, b)$). -/
theorem isCocommutative_clifford_iff_eq_idTheta
    (hC : Semigroup.IsCliffordSemigroup S) (θ : S → S → S) :
    YangBaxter.IsCocommutative (ofSemigroup θ) ↔
      ofSemigroup θ = ofSemigroup (idTheta S) := by
  rw [isCocommutative_clifford_iff hC]
  constructor
  · intro h
    ext ⟨a, b⟩
    · rfl
    · exact h a b
  · intro h a b
    simpa only [ofSemigroup_apply, idTheta_apply] using congr_arg Prod.snd (congr_fun h (a, b))

end Proposition9CommCocomm

end Papers.arxiv_2301_09944
