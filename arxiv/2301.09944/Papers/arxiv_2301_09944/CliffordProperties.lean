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
public import PaperLib.GroupTheory.InverseSemigroup.CongruencePair

/-!
# Properties of Pentagon Solutions on Clifford Semigroups

This module formalizes Section 2 of `arXiv:2301.09944v1` (Mazzotta, Pérez-Calabuig, and
Stefanelli, *Set-theoretical solutions of the pentagon equation on Clifford semigroups*, lines
303–460):

1. **General inverse-semigroup pentagon identities (Proposition 4)**: bundled identity
   `prop_properties_theta` on arbitrary inverse semigroups, using
   `PaperLib.PentagonEquation.theta_star_self`, `PaperLib.PentagonEquation.theta_star_mul_self_eq`,
   `PaperLib.PentagonEquation.theta_star_mul_self_mem_idempotents`, and
   `PaperLib.PentagonEquation.theta_mul_star_self_eq_comp` to unite
   $\theta_a(a^*) = (\theta_{a a^*}(a))^*$,
   $\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^* \in E(S)$, and
   $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$.
2. **Kernel of a solution (Definition 5)**: `cliffordKernel`, consisting of all $a \in S$ such that
   $\theta_e(a) \in E(S)$ whenever $e \in E(S)$ and $e \le a$.
3. **Idempotent preservation and inverse laws (Lemma 6 and Corollary 7)**:
   $\theta_a(e) \in E(S)$ for $a \le e$, $\theta_{e a}(k) \in E(S)$ for $k \in K$ with
   $e \le a, k$, and for $a \le b$ the semigroup inverse $(\theta_a(b))^* = \theta_{a b}(b^*)$,
   so $\theta_a(b) \in G_{\theta_a(b b^*)}$.
4. **Normality of the kernel (Theorem 8)**: `cliffordKernel θ` is a full, self-conjugate inverse
   subsemigroup (`isNormalSubsemigroup_cliffordKernel` and `cliffordKernelNormal`).
5. **Commutative and cocommutative solutions (Proposition 9)**: complete characterization of
   commutative and cocommutative pentagon solutions on a Clifford semigroup.

## Main declarations

- `isCongruencePair_top_iff`, `conOfPair_rel`, `isGroupCongruence_conOfPair_iff`: preserved
  congruence-pair bridges to `PaperLib.InverseSemigroup`.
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
- Proposition 4 (lines 308–332): `prop_properties_theta`,
  `PaperLib.PentagonEquation.theta_star_self`, `PaperLib.PentagonEquation.theta_star_mul_self_eq`,
  `PaperLib.PentagonEquation.theta_star_mul_self_mem_idempotents`,
  `PaperLib.PentagonEquation.theta_mul_star_self_eq_comp`.
- Definition 5 (lines 338–344): `cliffordKernel`.
- Lemma 6 (lines 350–376): `theta_mem_idempotents_of_cliffordLE`,
  `theta_idempotent_mul_mem_idempotents`.
- Corollary 7 (lines 380–392): `isSemigroupInverse_theta_of_cliffordLE`,
  `star_theta_eq_of_cliffordLE`, `theta_mul_star_eq_of_cliffordLE`, `greenH_theta_of_cliffordLE`.
- Theorem 8 (lines 399–432): `isNormalSubsemigroup_cliffordKernel`, `cliffordKernelNormal`.
- Proposition 9 (lines 447–460): `isCommutative_clifford_iff`, `isCocommutative_clifford_iff`,
  `isCocommutative_clifford_iff_eq_idTheta`.

## Formalization Notes

In `main.tex` (`arXiv:2301.09944v1`, Theorem 8 proof, lines
403–430), the intermediate claim at line 411 that $\theta_e(a^{-1}) \in E(S)$ (and similarly
$\theta_{e a^{-1} k}(a) \in E(S)$ at lines 428–429) cites Lemma 6(1) from $e \le a^{-1}$; however,
Lemma 6(1) applies to $\theta_x(f)$ with $f \in E(S)$ and $x \le f$, rather than $\theta_f(x)$ with
$f \le x$, and the claimed $\theta_e(a^{-1}) \in E(S)$ fails in general (see
`clifford_idTheta_star_not_mem_idempotents` on
`Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))` with `idTheta`). The theorem
statement itself remains true unconditionally, proved here via `conj_mem_cliffordKernel`.
-/

public section

namespace Papers.arxiv_2301_09944

open YangBaxter PaperLib.PentagonEquation

section CongruencePairPreserved

/-- Recalled characterization of `(K, ⊤)` as a congruence pair from `PaperLib.InverseSemigroup`.
-/
theorem isCongruencePair_top_iff {S : Type*} [InverseSemigroup S] {K : Set S} :
    PaperLib.InverseSemigroup.IsCongruencePair K (⊤ : Con (Semigroup.IdempotentPoset S)) ↔
      PaperLib.InverseSemigroup.IsNormalSubsemigroup K ∧
        ∀ a e : S, e ∈ InverseSemigroup.idempotents S → a * e ∈ K → a ∈ K :=
  PaperLib.InverseSemigroup.isCongruencePair_top_iff

/-- Recalled elementwise relation characterization for `PaperLib.InverseSemigroup.conOfPair`. -/
theorem conOfPair_rel {S : Type*} [InverseSemigroup S]
    (P : PaperLib.InverseSemigroup.CongruencePair S) {a b : S} :
    PaperLib.InverseSemigroup.conOfPair P a b ↔
      P.trace ⟨star a * a, InverseSemigroup.star_mul_self_mem_idempotents a⟩
        ⟨star b * b, InverseSemigroup.star_mul_self_mem_idempotents b⟩ ∧
        a * star b ∈ (P.ker : Set S) :=
  PaperLib.InverseSemigroup.conOfPair_rel P

/-- Recalled characterization of group congruences via universal trace on
`PaperLib.InverseSemigroup.conOfPair`. -/
theorem isGroupCongruence_conOfPair_iff {S : Type*} [InverseSemigroup S] [Nonempty S]
    (P : PaperLib.InverseSemigroup.CongruencePair S) :
    (PaperLib.InverseSemigroup.conOfPair P).IsGroupCongruence ↔ P.trace = ⊤ :=
  PaperLib.InverseSemigroup.isGroupCongruence_conOfPair_iff P

end CongruencePairPreserved

/-! ### 1. Proposition 4 and Kernel (Definition 5) -/

section Prop4AndKernel

/-- Combined inverse-semigroup pentagon identities: on any inverse semigroup `S` (not necessarily
Clifford), every `YangBaxter.IsPentagonTheta θ` satisfies
(1) $\theta_a(a^*) = (\theta_{a a^*}(a))^*$,
(2) $\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^* \in E(S)$, and
(3) $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$. -/
theorem prop_properties_theta {S : Type*} [InverseSemigroup S]
    {θ : S → S → S} (hθ : IsPentagonTheta θ) (a : S) :
    θ a (star a) = star (θ (a * star a) a) ∧
      (θ a (star a * a) = θ a (star a) * star (θ a (star a)) ∧
        θ a (star a * a) ∈ InverseSemigroup.idempotents S) ∧
      θ (a * star a) = θ (θ (star a) (a * star a)) ∘ θ (star a) :=
  ⟨theta_star_self hθ a,
    ⟨theta_star_mul_self_eq hθ a, theta_star_mul_self_mem_idempotents hθ a⟩,
    theta_mul_star_self_eq_comp hθ a⟩

/-- The *kernel* $K = \{a \in S \mid \forall e \in E(S),\; e \le a \implies \theta_e(a) \in E(S)\}$
of a semigroup pentagon family $\theta$ on an inverse semigroup `S`. -/
@[nolint defsWithUnderscore]
def cliffordKernel {S : Type*} [InverseSemigroup S] (θ : S → S → S) : Set S :=
  {a : S | ∀ e ∈ InverseSemigroup.idempotents S, cliffordLE e a →
    θ e a ∈ InverseSemigroup.idempotents S}

/-- Definitional unfolding of `cliffordKernel`. -/
lemma cliffordKernel_def {S : Type*} [InverseSemigroup S] (θ : S → S → S) :
    cliffordKernel θ =
      {a : S | ∀ e ∈ InverseSemigroup.idempotents S, cliffordLE e a →
        θ e a ∈ InverseSemigroup.idempotents S} := by rfl

/-- Membership characterization for `cliffordKernel`. -/
@[grind =]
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
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    {a e : S} (he : e ∈ InverseSemigroup.idempotents S) (hle : cliffordLE a e) :
    θ a e ∈ InverseSemigroup.idempotents S := by
  have hae : a * e = a := (mul_idempotent_of_cliffordLE hC he hle).1
  have hee : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  have hp1 := hθ.mul_theta_mul a e e
  rw [hae, hee] at hp1
  exact InverseSemigroup.mem_idempotents_iff.mpr hp1

/-- On a Clifford semigroup `S`, if $k \in K$, $e \in E(S)$, $e \le a$, and $e \le k$, then
$\theta_{e a}(k) \in E(S)$. -/
theorem theta_idempotent_mul_mem_idempotents
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    {a k e : S} (hk : k ∈ cliffordKernel θ) (he : e ∈ InverseSemigroup.idempotents S)
    (hea : cliffordLE e a) (hek : cliffordLE e k) :
    θ (e * a) k ∈ InverseSemigroup.idempotents S := by
  have hθek : θ e k ∈ InverseSemigroup.idempotents S := hk e he hek
  have hstar_a_mul : star a * (e * a) = e := by
    rw [← mul_assoc, ← hC e he (star a), mul_assoc, ← hC.mul_star_eq_star_mul a]
    exact (cliffordLE_idempotent_left_iff he).mp hea
  have hp2 : θ (e * a) k = θ (θ (star a) (e * a)) (θ e k) := by
    have h := hθ.theta_theta_eq (star a) (e * a) k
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
            (hθ.mul_theta_mul (star a) (e * a) (k * star k)).symm
      _ = θ (star a) (e * a) * θ e (k * star k) := by rw [hstar_a_mul]
      _ = θ (star a) (e * a) * (θ e k * θ (e * k) (star k)) := by
            rw [hθ.mul_theta_mul e k (star k)]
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
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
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
          = θ a (b * star b) * θ (a * b * star b) b := by
            rw [hθ.mul_theta_mul a b (star b), hab_star]
      _ = θ a (b * star b) * θ (a * (b * star b)) b := by rw [mul_assoc]
      _ = θ a ((b * star b) * b) := hθ.mul_theta_mul a (b * star b) b
      _ = θ a b := by rw [InverseSemigroup.mul_star_mul_self b]
  · calc
      θ (a * b) (star b) * θ a b * θ (a * b) (star b)
          = θ (a * b) (star b) * θ (a * b * star b) b * θ (a * b) (star b) := by rw [hab_star]
      _ = θ (a * b) (star b * b) * θ ((a * b) * (star b * b)) (star b) := by
            rw [hθ.mul_theta_mul (a * b) (star b) b, mul_assoc a b (star b * b),
              ← mul_assoc b (star b) b, InverseSemigroup.mul_star_mul_self b]
      _ = θ (a * b) ((star b * b) * star b) := hθ.mul_theta_mul (a * b) (star b * b) (star b)
      _ = θ (a * b) (star b) := by rw [InverseSemigroup.star_mul_self_mul_star b]

/-- On a Clifford semigroup `S`, if $a \le b$, then $(\theta_a(b))^* = \theta_{a b}(b^*)$. -/
theorem star_theta_eq_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    {a b : S} (hle : cliffordLE a b) :
    star (θ a b) = θ (a * b) (star b) :=
  ((InverseSemigroup.isSemigroupInverse_iff_eq_star (θ a b) (θ (a * b) (star b))).mp
    (isSemigroupInverse_theta_of_cliffordLE hC hθ hle)).symm

/-- On a Clifford semigroup `S`, if $a \le b$, then
$\theta_a(b b^*) = \theta_a(b) (\theta_a(b))^*$. -/
theorem theta_mul_star_eq_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    {a b : S} (hle : cliffordLE a b) :
    θ a (b * star b) = θ a b * star (θ a b) := by
  rw [star_theta_eq_of_cliffordLE hC hθ hle, hθ.mul_theta_mul a b (star b)]

/-- On a Clifford semigroup `S`, if $a \le b$, then $\theta_a(b) \in G_{\theta_a(b b^*)}$. -/
theorem greenH_theta_of_cliffordLE
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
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
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) :
    InverseSemigroup.idempotents S ⊆ cliffordKernel θ :=
  fun _ hk _ _ hek ↦ theta_mem_idempotents_of_cliffordLE hC hθ hk hek

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under multiplication. -/
theorem mul_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    {k h : S} (hk : k ∈ cliffordKernel θ) (hh : h ∈ cliffordKernel θ) :
    k * h ∈ cliffordKernel θ := by
  intro e he hekh
  obtain ⟨hek, heh⟩ := (cliffordLE_mul_iff hC).mp hekh
  rw [← hθ.mul_theta_mul e k h]
  exact InverseSemigroup.mul_mem_idempotents (hk e he hek)
    (theta_idempotent_mul_mem_idempotents hC hθ hh he hek heh)

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under `star`. -/
theorem star_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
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
  have hθ_mul_f : θ e (star k) * f = g := hθ.mul_theta_mul e (star k) k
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
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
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
    have hp := hθ.mul_theta_mul e (e * star k) (e * k)
    have he_esq : e * (e * star k) = e * star k := by
      rw [← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
    rwa [he_esq, hθe_esk_eq, he_prod] at hp
  have h2 : θ (e * star k) (e * k) * θ e e = θ (e * star k) (e * k) := by
    have hp := hθ.mul_theta_mul (e * star k) (e * k) e
    have hek_e : (e * k) * e = e * k := by
      rw [mul_assoc, ← hC e he k, ← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
    rwa [he_prod, hek_e] at hp
  have h_eq : θ (e * star k) (e * k) = θ e e := by
    rw [← h2, InverseSemigroup.comm_of_idempotent hθesk_ek_idem hθee_idem, h1]
  funext c
  have hp_left := hθ.theta_theta_eq (e * star k) (e * k) c
  rw [h_eq, he_prod] at hp_left
  have hp_right := hθ.theta_theta_eq e e c
  rw [InverseSemigroup.mem_idempotents_iff.mp he] at hp_right
  exact hp_left.symm.trans hp_right

/-- On a Clifford semigroup `S`, `cliffordKernel θ` is closed under conjugation
`star a * k * a`. -/
theorem conj_mem_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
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
    have hp := hθ.theta_theta_eq (e * a) e (star a * k * a)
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
            (hθ.mul_theta_mul (e * a) (star a) (k * a)).symm
      _ = θ (e * a) (star a) * (θ e k * θ (e * k) a) := by
            rw [hea_star_a, hθ.mul_theta_mul e k a]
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
        hθ.mul_theta_mul (e * a) (star a * k * a) (star a * star k * a * e)
    exact (cliffordLE_iff_exists_mul hC).mpr ⟨_, Or.inr hp1.symm⟩
  rw [hp2]
  exact theta_mem_idempotents_of_cliffordLE hC hθ hθea_conj_idem hf₁_le

/-- On any Clifford semigroup `S`, `cliffordKernel θ` is a normal inverse subsemigroup of `S`. -/
theorem isNormalSubsemigroup_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) :
    PaperLib.InverseSemigroup.IsNormalSubsemigroup (cliffordKernel θ) :=
  ⟨⟨fun _ _ hk hh ↦ mul_mem_cliffordKernel hC hθ hk hh,
      fun _ hk ↦ star_mem_cliffordKernel hC hθ hk⟩,
    idempotents_subset_cliffordKernel hC hθ,
    fun {a _} hk ↦ conj_mem_cliffordKernel hC hθ a hk⟩

/-- Bundled normal inverse subsemigroup `cliffordKernelNormal` associated to a semigroup pentagon
solution on a Clifford semigroup `S`. -/
@[nolint defsWithUnderscore]
def cliffordKernelNormal
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) :
    PaperLib.InverseSemigroup.NormalSubsemigroup S :=
  PaperLib.InverseSemigroup.NormalSubsemigroup.ofSet (isNormalSubsemigroup_cliffordKernel hC hθ)

/-- Underlying carrier set of `cliffordKernelNormal`. -/
@[simp, grind =]
lemma coe_cliffordKernelNormal
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) :
    (cliffordKernelNormal hC hθ : Set S) = cliffordKernel θ := by rfl

/-- Membership in `cliffordKernelNormal`. -/
@[simp, grind =]
lemma mem_cliffordKernelNormal_iff
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) {a : S} :
    a ∈ cliffordKernelNormal hC hθ ↔ a ∈ cliffordKernel θ := by exact Iff.rfl

/-- Concrete witness on `Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))` with
`θ = idTheta S`, `e = 1`, `a = ⟨Multiplicative.ofAdd 1⟩`, and `k = 1`: `k ∈ cliffordKernel θ` and
`cliffordLE e (star a * k * a)` hold, while `θ e (star a) ∉ idempotents S`. -/
theorem clifford_idTheta_star_not_mem_idempotents :
    let S := Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))
    let θ : S → S → S := idTheta S
    let e : S := 1
    let a : S := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
    let k : S := 1
    Semigroup.IsCliffordSemigroup S ∧ IsPentagonTheta θ ∧
      e ∈ InverseSemigroup.idempotents S ∧ k ∈ cliffordKernel θ ∧
      cliffordLE e (star a * k * a) ∧
      θ e (star a) ∉ InverseSemigroup.idempotents S := by
  let S := Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))
  let θ : S → S → S := idTheta S
  let e : S := 1
  let a : S := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
  let k : S := 1
  refine ⟨Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup _,
    isPentagonTheta_idTheta, ?_, ?_, ?_, ?_⟩
  · exact InverseSemigroup.mem_idempotents_iff.mpr (mul_one (1 : S))
  · intro u _ _
    simpa only [θ, idTheta_apply, k] using
      InverseSemigroup.mem_idempotents_iff.mpr (mul_one (1 : S))
  · have hconj : star a * k * a = (1 : S) := by
      change a⁻¹ * (1 : S) * a = 1
      rw [mul_one, inv_mul_cancel]
    rw [hconj]
  · intro hidem
    change idTheta _ _ _ ∈ _ at hidem
    rw [idTheta_apply] at hidem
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

/-- On a Clifford semigroup `S`, a pentagon solution `YangBaxter.pentagonMap θ` is commutative if
and only if `S` is commutative and $\theta_a = \gamma$ for every $a \in S$, for a single idempotent
semigroup endomorphism $\gamma : S \to_{\mathrm{n}*} S$. -/
theorem isCommutative_clifford_iff
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) :
    YangBaxter.IsCommutative (pentagonMap θ) ↔
      (∀ a b : S, a * b = b * a) ∧
        ∃ γ : S →ₙ* S, (∀ x : S, γ (γ x) = γ x) ∧ ∀ a : S, θ a = γ := by
  classical
  rw [isCommutative_pentagonMap_iff]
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
      · have hp1 := hθ.mul_theta_mul a₀ x y
        rw [hθ_const (a₀ * x) a₀] at hp1
        exact hp1.symm
      · have hp2 := hθ.theta_theta_eq a₀ a₀ x
        change θ a₀ (θ a₀ x) = θ a₀ x
        rwa [hθ_const (θ a₀ a₀) a₀, hθ_const (a₀ * a₀) a₀] at hp2
  · rintro ⟨hmul_comm, γ, -, hθ_eq⟩
    refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_⟩
    · rw [mul_assoc, hmul_comm c b, mul_assoc]
    · rw [hθ_eq a, hθ_eq (a * b)]

/-- On a Clifford semigroup `S`, `YangBaxter.pentagonMap θ` is cocommutative if and only if
$\theta_a(b) = b$ for all $a, b \in S$ (holding in particular for every semigroup pentagon solution
on `S`). -/
theorem isCocommutative_clifford_iff
    (hC : Semigroup.IsCliffordSemigroup S) (θ : S → S → S) :
    YangBaxter.IsCocommutative (pentagonMap θ) ↔ ∀ a b : S, θ a b = b := by
  rw [isCocommutative_pentagonMap_iff]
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
    have hθ_id : θ = idTheta S :=
      funext fun a ↦ funext fun b ↦ (h a b).trans (idTheta_apply a b).symm
    rw [hθ_id]
    exact (isCocommutative_pentagonMap_iff (idTheta S)).mp isCocommutative_pentagonMap_idTheta

/-- On a Clifford semigroup `S`, `YangBaxter.pentagonMap θ` is cocommutative if and only if it
equals `YangBaxter.pentagonMap (PaperLib.PentagonEquation.idTheta S)`
($\mathcal{I}(a, b) = (a b, b)$). -/
theorem isCocommutative_clifford_iff_eq_idTheta
    (hC : Semigroup.IsCliffordSemigroup S) (θ : S → S → S) :
    YangBaxter.IsCocommutative (pentagonMap θ) ↔
      pentagonMap θ = pentagonMap (idTheta S) := by
  rw [isCocommutative_clifford_iff hC]
  constructor
  · intro h
    funext ⟨a, b⟩
    simp only [pentagonMap_apply, idTheta_apply, h a b]
  · intro h a b
    simpa only [pentagonMap_apply, idTheta_apply] using congr_arg Prod.snd (congr_fun h (a, b))

end Proposition9CommCocomm

end Papers.arxiv_2301_09944
