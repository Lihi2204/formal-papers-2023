module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulderico Dardano, Bruno Dinis, Giuseppina
   Terzo, "Assemblies as Semigroups", arXiv:2309.11078, https://arxiv.org/abs/2309.11078.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11078.Defs

/-!
# Subassemblies and Assembly Homomorphisms

Formalization of Sections 3 and 4 of *Assemblies as Semigroups* (`arXiv:2309.11078`v1,
Ulderico Dardano, Bruno Dinis, Giuseppina Terzo):

- `IsSubassembly`: characterization of nonempty subsets closed under `x * s y` as subassemblies
  closed under `*`, `e`, and `s`, inducing `IsAssembly` on the `Subsemigroup`, with Clifford
  components `B ∩ cliffordComponent f` (Proposition 3.1).
- Product subassemblies `G ×ˢ H` (Section 3 Example 3.2(6)), intersections and commutative products
  of subassemblies (Proposition 3.3), and the repaired center subassembly `center A` when nonempty
  (Proposition 3.5).
- Assembly homomorphisms: automatic preservation of `e` and `s` by semigroup homomorphisms
  (Proposition 4.1), image subassembly (Proposition 4.4), fiberwise group homomorphisms
  `componentHom` and repaired componentwise injectivity/surjectivity (Proposition 4.5), the
  assembly kernel `homKernel` and repaired injectivity criterion (Corollary 4.6), and the repaired
  criterion for no nontrivial homomorphisms to a group (Example 4.7).
-/

public section

namespace Papers.arxiv_2309_11078

section Subassemblies

variable {A : Type*} [Semigroup A]

/-- A subset `B` of an assembly `A` is a **subassembly** if it is nonempty and closed under
`(x, y) ↦ x * s y` (equivalently, closed under `*`, `e`, and `s`). -/
@[expose] def IsSubassembly [IsAssembly A] (B : Set A) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, x * Assembly.s y ∈ B

lemma isSubassembly_def [IsAssembly A] (B : Set A) :
    IsSubassembly B = (B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, x * Assembly.s y ∈ B) := rfl

@[simp, grind =]
theorem isSubassembly_iff [IsAssembly A] {B : Set A} :
    IsSubassembly B ↔ B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, x * Assembly.s y ∈ B :=
  Iff.rfl

/-- Proposition `Theoremsubassembly`: a nonempty subset `B` of an assembly `A` satisfies
`∀ x ∈ B, ∀ y ∈ B, x * s y ∈ B` if and only if `B` is closed under `*`, `e`, and `s`. -/
theorem isSubassembly_iff_closed [IsAssembly A] {B : Set A} :
    IsSubassembly B ↔
      B.Nonempty ∧ (∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) ∧
        (∀ x ∈ B, Assembly.e x ∈ B) ∧ (∀ x ∈ B, Assembly.s x ∈ B) := by
  constructor
  · rintro ⟨hne, hclosed⟩
    have he_mem : ∀ x ∈ B, Assembly.e x ∈ B := fun x hx ↦ by
      simpa [Assembly.mul_s] using hclosed x hx x hx
    have hs_mem : ∀ x ∈ B, Assembly.s x ∈ B := fun x hx ↦ by
      have h := hclosed (Assembly.e x) (he_mem x hx) x hx
      rwa [← Assembly.e_s x, Assembly.e_mul] at h
    have hmul_mem : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B := fun x hx y hy ↦ by
      simpa [Assembly.s_s] using hclosed x hx (Assembly.s y) (hs_mem y hy)
    exact ⟨hne, hmul_mem, he_mem, hs_mem⟩
  · rintro ⟨hne, hmul, _, hs⟩
    exact ⟨hne, fun x hx y hy ↦ hmul x hx (Assembly.s y) (hs y hy)⟩

namespace IsSubassembly

theorem nonempty [IsAssembly A] {B : Set A} (hB : IsSubassembly B) : B.Nonempty := hB.1

theorem mul_mem [IsAssembly A] {B : Set A} (hB : IsSubassembly B) {x y : A}
    (hx : x ∈ B) (hy : y ∈ B) : x * y ∈ B :=
  (isSubassembly_iff_closed.mp hB).2.1 x hx y hy

theorem e_mem [IsAssembly A] {B : Set A} (hB : IsSubassembly B) {x : A}
    (hx : x ∈ B) : Assembly.e x ∈ B :=
  (isSubassembly_iff_closed.mp hB).2.2.1 x hx

theorem s_mem [IsAssembly A] {B : Set A} (hB : IsSubassembly B) {x : A}
    (hx : x ∈ B) : Assembly.s x ∈ B :=
  (isSubassembly_iff_closed.mp hB).2.2.2 x hx

/-- View a subassembly `B` as a `Subsemigroup A`. -/
@[expose]
def toSubsemigroup [IsAssembly A] {B : Set A} (hB : IsSubassembly B) : Subsemigroup A where
  carrier := B
  mul_mem' := hB.mul_mem

@[simp]
theorem coe_toSubsemigroup [IsAssembly A] {B : Set A} (hB : IsSubassembly B) :
    (hB.toSubsemigroup : Set A) = B := rfl

private theorem sub_a1_unique [IsAssembly A] {B : Set A} (hB : IsSubassembly B)
    (ha1 : HasAssemblyA1 hB.toSubsemigroup) (x : hB.toSubsemigroup) :
    (a1Id ha1 x).1 = Assembly.e x.1 := by
  have h1 : x * ⟨Assembly.e x.1, hB.e_mem x.2⟩ = x := Subtype.ext (Assembly.mul_e x.1)
  have h2 : ⟨Assembly.e x.1, hB.e_mem x.2⟩ * x = x := Subtype.ext (Assembly.e_mul x.1)
  have hab : ∀ f : hB.toSubsemigroup, x * f = x → f * x = x →
      ⟨Assembly.e x.1, hB.e_mem x.2⟩ * f = ⟨Assembly.e x.1, hB.e_mem x.2⟩ ∧
        f * ⟨Assembly.e x.1, hB.e_mem x.2⟩ = ⟨Assembly.e x.1, hB.e_mem x.2⟩ := by
    intro f hxf hfx
    have h' := Assembly.e_absorb (congrArg Subtype.val hxf) (congrArg Subtype.val hfx)
    exact ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
  exact congrArg Subtype.val (a1Id_unique ha1 h1 h2 hab).symm

/-- The induced `IsAssembly` structure on `hB.toSubsemigroup` whose local identity and inverse
are the restrictions of `Assembly.e` and `Assembly.s`. -/
theorem isAssembly [IsAssembly A] {B : Set A} (hB : IsSubassembly B) :
    IsAssembly hB.toSubsemigroup := by
  have hne : Nonempty hB.toSubsemigroup := ⟨⟨hB.nonempty.some, hB.nonempty.some_mem⟩⟩
  have ha1 : HasAssemblyA1 hB.toSubsemigroup := by
    intro x
    refine ⟨⟨Assembly.e x.1, hB.e_mem x.2⟩, Subtype.ext (Assembly.mul_e x.1),
      Subtype.ext (Assembly.e_mul x.1), fun f hxf hfx ↦ ?_⟩
    have hab := Assembly.e_absorb (congrArg Subtype.val hxf) (congrArg Subtype.val hfx)
    exact ⟨Subtype.ext hab.1, Subtype.ext hab.2⟩
  refine ⟨hne, ha1, fun x ↦ ?_, fun x y ↦ Subtype.ext ?_⟩
  · refine ⟨⟨Assembly.s x.1, hB.s_mem x.2⟩, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [sub_a1_unique hB ha1 x]; exact Assembly.mul_s x.1
    · rw [sub_a1_unique hB ha1 x]; exact Assembly.s_mul x.1
    · rw [sub_a1_unique hB ha1 ⟨Assembly.s x.1, hB.s_mem x.2⟩,
        sub_a1_unique hB ha1 x, Assembly.e_s]
  · rw [sub_a1_unique hB ha1 (x * y)]
    change Assembly.e (x.1 * y.1) = (a1Id ha1 x).1 * (a1Id ha1 y).1
    rw [sub_a1_unique hB ha1 x, sub_a1_unique hB ha1 y]
    exact Assembly.e_mul_eq x.1 y.1

/-- On the induced assembly `hB.toSubsemigroup`, the canonical `e` agrees with `Assembly.e`. -/
theorem e_coe [IsAssembly A] {B : Set A} (hB : IsSubassembly B) (x : hB.toSubsemigroup) :
    @Assembly.e _ _ hB.isAssembly x = ⟨Assembly.e x.1, hB.e_mem x.2⟩ := by
  let _inst := hB.isAssembly
  refine (@Assembly.e_unique hB.toSubsemigroup _ hB.isAssembly x ⟨Assembly.e x.1, hB.e_mem x.2⟩
    (Subtype.ext (Assembly.mul_e x.1)) (Subtype.ext (Assembly.e_mul x.1)) fun f hxf hfx ↦ ?_).symm
  have hab := Assembly.e_absorb (congrArg Subtype.val hxf) (congrArg Subtype.val hfx)
  exact ⟨Subtype.ext hab.1, Subtype.ext hab.2⟩

/-- On the induced assembly `hB.toSubsemigroup`, the canonical `s` agrees with `Assembly.s`. -/
theorem s_coe [IsAssembly A] {B : Set A} (hB : IsSubassembly B) (x : hB.toSubsemigroup) :
    @Assembly.s _ _ hB.isAssembly x = ⟨Assembly.s x.1, hB.s_mem x.2⟩ := by
  let _inst := hB.isAssembly
  refine (@Assembly.s_unique hB.toSubsemigroup _ hB.isAssembly x ⟨Assembly.s x.1, hB.s_mem x.2⟩
    ?_ ?_ ?_).symm
  · rw [e_coe hB x]; exact Subtype.ext (Assembly.mul_s x.1)
  · rw [e_coe hB x]; exact Subtype.ext (Assembly.s_mul x.1)
  · rw [e_coe hB _, e_coe hB x]; exact Subtype.ext (Assembly.e_s x.1)

/-- Second part of Proposition `Theoremsubassembly`: if `f ∈ B`, then the Clifford component of `B`
at `⟨f, hfB⟩` equals `(↑) ⁻¹' (Assembly.cliffordComponent f)`. -/
theorem cliffordComponent_eq [IsAssembly A] {B : Set A} (hB : IsSubassembly B)
    {f : A} (hfB : f ∈ B) :
    @Assembly.cliffordComponent _ _ hB.isAssembly ⟨f, hfB⟩ =
      ((↑) : hB.toSubsemigroup → A) ⁻¹' Assembly.cliffordComponent f := by
  ext x
  let _inst := hB.isAssembly
  simp only [Assembly.mem_cliffordComponent_iff, Set.mem_preimage, e_coe hB x, Subtype.ext_iff]

end IsSubassembly

/-- Product assembly instance on `A × B`. -/
instance instProdAssembly [IsAssembly A] {B : Type*} [Semigroup B] [IsAssembly B] :
    IsAssembly (A × B) := by
  have hne : Nonempty (A × B) := ⟨(Assembly.nonempty A).some, (Assembly.nonempty B).some⟩
  have ha1 : HasAssemblyA1 (A × B) := fun ⟨a, b⟩ ↦
    ⟨(Assembly.e a, Assembly.e b), Prod.ext (Assembly.mul_e a) (Assembly.mul_e b),
      Prod.ext (Assembly.e_mul a) (Assembly.e_mul b), fun _ hxf hfx ↦
        ⟨Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).1
            (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).1,
         Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).2
            (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).2⟩⟩
  have he_prod : ∀ x : A × B, a1Id ha1 x = (Assembly.e x.1, Assembly.e x.2) := fun ⟨a, b⟩ ↦
    (a1Id_unique ha1 (Prod.ext (Assembly.mul_e a) (Assembly.mul_e b))
      (Prod.ext (Assembly.e_mul a) (Assembly.e_mul b)) fun _ hxf hfx ↦
        ⟨Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).1
            (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).1,
         Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).2
            (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).2⟩).symm
  refine ⟨hne, ha1, fun ⟨a, b⟩ ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨(Assembly.s a, Assembly.s b), ?_, ?_, ?_⟩
    · rw [he_prod ⟨a, b⟩]; exact Prod.ext (Assembly.mul_s a) (Assembly.mul_s b)
    · rw [he_prod ⟨a, b⟩]; exact Prod.ext (Assembly.s_mul a) (Assembly.s_mul b)
    · rw [he_prod (Assembly.s a, Assembly.s b), he_prod (a, b), Assembly.e_s, Assembly.e_s]
  · rw [he_prod (x * y), he_prod x, he_prod y]
    exact Prod.ext (Assembly.e_mul_eq x.1 y.1) (Assembly.e_mul_eq x.2 y.2)

@[simp]
theorem prod_e [IsAssembly A] {B : Type*} [Semigroup B] [IsAssembly B] (x : A × B) :
    Assembly.e x = (Assembly.e x.1, Assembly.e x.2) :=
  (Assembly.e_unique (Prod.ext (Assembly.mul_e x.1) (Assembly.mul_e x.2))
    (Prod.ext (Assembly.e_mul x.1) (Assembly.e_mul x.2)) fun _ hxf hfx ↦
      ⟨Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).1
          (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).1,
       Prod.ext (Assembly.e_absorb (congrArg Prod.fst hxf) (congrArg Prod.fst hfx)).2
          (Assembly.e_absorb (congrArg Prod.snd hxf) (congrArg Prod.snd hfx)).2⟩).symm

@[simp]
theorem prod_s [IsAssembly A] {B : Type*} [Semigroup B] [IsAssembly B] (x : A × B) :
    Assembly.s x = (Assembly.s x.1, Assembly.s x.2) :=
  (Assembly.s_unique (prod_e x ▸ Prod.ext (Assembly.mul_s x.1) (Assembly.mul_s x.2))
    (prod_e x ▸ Prod.ext (Assembly.s_mul x.1) (Assembly.s_mul x.2))
    (by simp [prod_e])).symm

/-- Example 3.2(6): the Cartesian product `G ×ˢ H` of subassemblies `G ⊆ A` and `H ⊆ B` is a
subassembly of `A × B`. -/
theorem isSubassembly_prod [IsAssembly A] {B : Type*} [Semigroup B] [IsAssembly B]
    {G : Set A} {H : Set B} (hG : IsSubassembly G) (hH : IsSubassembly H) :
    IsSubassembly (G ×ˢ H) := by
  refine ⟨⟨(hG.nonempty.some, hH.nonempty.some),
    hG.nonempty.some_mem, hH.nonempty.some_mem⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩
  rw [prod_s]
  exact ⟨hG.2 a ha c hc, hH.2 b hb d hd⟩

/-- Proposition `P:Intandsumassemb` (part 1): if `B, C` are subassemblies of `A` and `B ∩ C` is
nonempty, then `B ∩ C` is a subassembly of `A`. -/
theorem isSubassembly_inter [IsAssembly A] {B C : Set A}
    (hB : IsSubassembly B) (hC : IsSubassembly C) (hne : (B ∩ C).Nonempty) :
    IsSubassembly (B ∩ C) :=
  ⟨hne, fun x hx y hy ↦ ⟨hB.2 x hx.1 y hy.1, hC.2 x hx.2 y hy.2⟩⟩

/-- Proposition `P:Intandsumassemb` (part 2): if `A` is a commutative assembly and `B, C` are
subassemblies of `A`, then the pointwise product `{b * c | b ∈ B, c ∈ C}` is a subassembly of
`A`. -/
theorem isSubassembly_setMul {A : Type*} [CommSemigroup A] [IsAssembly A] {B C : Set A}
    (hB : IsSubassembly B) (hC : IsSubassembly C) :
    IsSubassembly {z : A | ∃ b ∈ B, ∃ c ∈ C, b * c = z} := by
  have hcent : ∀ f ∈ idempotents A, ∀ x : A, f * x = x * f :=
    fun f _ x ↦ mul_comm f x
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  refine ⟨⟨b₀ * c₀, b₀, hb₀, c₀, hc₀, rfl⟩, ?_⟩
  rintro x ⟨u, hu, r, hr, rfl⟩ y ⟨v, hv, t, ht, rfl⟩
  refine ⟨u * Assembly.s v, hB.2 u hu v hv, r * Assembly.s t, hC.2 r hr t ht, ?_⟩
  rw [Assembly.s_mul_of_idem_central hcent v t]
  calc
    (u * Assembly.s v) * (r * Assembly.s t)
      = u * (Assembly.s v * r) * Assembly.s t := by simp only [mul_assoc]
    _ = u * (r * Assembly.s v) * Assembly.s t := by rw [mul_comm (Assembly.s v) r]
    _ = (u * r) * (Assembly.s t * Assembly.s v) := by
      simp only [mul_assoc, mul_comm (Assembly.s v) (Assembly.s t)]

end Subassemblies

section Center

/-- The **center** $Z(A) = \{z \in A \mid \forall a \in A,\ z a = a z\}$ of an assembly $A$. -/
@[expose] def center (A : Type*) [Semigroup A] : Set A :=
  {z : A | ∀ a : A, z * a = a * z}

lemma center_def (A : Type*) [Semigroup A] :
    center A = {z : A | ∀ a : A, z * a = a * z} := rfl

section CenterLemmas

variable {A : Type*} [Semigroup A]

@[simp, grind =]
theorem mem_center_iff {z : A} : z ∈ center A ↔ ∀ a : A, z * a = a * z :=
  Iff.rfl

/-- Auxiliary lemma for `center`: if `z ∈ center A`, then `e z ∈ center A`. -/
theorem e_mem_center [IsAssembly A] {z : A} (hz : z ∈ center A) :
    Assembly.e z ∈ center A := by
  intro a
  have hL : (Assembly.e z * a) * Assembly.e z = Assembly.e z * a := by
    calc
      (Assembly.e z * a) * Assembly.e z
        = ((Assembly.s z * z) * a) * Assembly.e z := by rw [Assembly.s_mul]
      _ = Assembly.s z * ((z * a) * Assembly.e z) := by simp only [mul_assoc]
      _ = Assembly.s z * ((a * z) * Assembly.e z) := by rw [hz a]
      _ = Assembly.s z * (a * (z * Assembly.e z)) := by rw [mul_assoc a z]
      _ = Assembly.s z * (a * z) := by rw [Assembly.mul_e]
      _ = Assembly.s z * (z * a) := by rw [← hz a]
      _ = (Assembly.s z * z) * a := (mul_assoc _ _ _).symm
      _ = Assembly.e z * a := by rw [Assembly.s_mul]
  have hR : Assembly.e z * (a * Assembly.e z) = a * Assembly.e z := by
    calc
      Assembly.e z * (a * Assembly.e z)
        = Assembly.e z * (a * (z * Assembly.s z)) := by rw [Assembly.mul_s]
      _ = (Assembly.e z * (a * z)) * Assembly.s z := by simp only [mul_assoc]
      _ = (Assembly.e z * (z * a)) * Assembly.s z := by rw [← hz a]
      _ = ((Assembly.e z * z) * a) * Assembly.s z := by rw [mul_assoc (Assembly.e z) z]
      _ = (z * a) * Assembly.s z := by rw [Assembly.e_mul]
      _ = (a * z) * Assembly.s z := by rw [hz a]
      _ = a * (z * Assembly.s z) := mul_assoc _ _ _
      _ = a * Assembly.e z := by rw [Assembly.mul_s]
  exact hL.symm.trans ((mul_assoc (Assembly.e z) a (Assembly.e z)).trans hR)

/-- If `z ∈ center A`, then `s z ∈ center A`. -/
theorem s_mem_center [IsAssembly A] {z : A} (hz : z ∈ center A) :
    Assembly.s z ∈ center A := by
  intro a
  have hez : Assembly.e z ∈ center A := e_mem_center hz
  calc
    Assembly.s z * a
      = (Assembly.s z * Assembly.e z) * a := by rw [← Assembly.e_s z, Assembly.mul_e]
    _ = Assembly.s z * (Assembly.e z * a) := mul_assoc _ _ _
    _ = Assembly.s z * (a * Assembly.e z) := by rw [hez a]
    _ = Assembly.s z * (a * (z * Assembly.s z)) := by rw [Assembly.mul_s]
    _ = Assembly.s z * ((a * z) * Assembly.s z) := by rw [mul_assoc a z]
    _ = Assembly.s z * ((z * a) * Assembly.s z) := by rw [← hz a]
    _ = (Assembly.s z * z) * (a * Assembly.s z) := by simp only [mul_assoc]
    _ = Assembly.e z * (a * Assembly.s z) := by rw [Assembly.s_mul]
    _ = (a * Assembly.s z) * Assembly.e z := hez (a * Assembly.s z)
    _ = a * (Assembly.s z * Assembly.e z) := mul_assoc a (Assembly.s z) (Assembly.e z)
    _ = a * Assembly.s z := by rw [← Assembly.e_s z, Assembly.mul_e]

/-- Repaired Proposition 3.5: the center `center A` of an assembly `A` is closed under `*`,
`Assembly.e`, and `Assembly.s`, hence is a subassembly whenever `center A` is nonempty.
(Note: `center A` can be empty, e.g. in `LeftZeroSemigroup Bool`; see
`README.md#formalization-notes`.) -/
theorem isSubassembly_center [IsAssembly A] (hne : (center A).Nonempty) :
    IsSubassembly (center A) := by
  refine ⟨hne, fun x hx y hy a ↦ ?_⟩
  have hsy := s_mem_center hy
  calc
    (x * Assembly.s y) * a = x * (Assembly.s y * a) := mul_assoc x _ a
    _ = x * (a * Assembly.s y) := by rw [hsy a]
    _ = (x * a) * Assembly.s y := (mul_assoc x a _).symm
    _ = (a * x) * Assembly.s y := by rw [hx a]
    _ = a * (x * Assembly.s y) := mul_assoc a x _

end CenterLemmas

end Center

section Homomorphisms

variable {A B : Type*} [Semigroup A] [Semigroup B]

/-- Proposition `Prophom` (1): any semigroup homomorphism `φ : A →ₙ* B` between assemblies
preserves local identities `e(x)`. -/
@[simp]
theorem map_e [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) (x : A) :
    φ (Assembly.e x) = Assembly.e (φ x) := by
  refine Assembly.e_unique ?_ ?_ fun f hxf hfx ↦ ?_
  · rw [← map_mul, Assembly.mul_e]
  · rw [← map_mul, Assembly.e_mul]
  · refine ⟨?_, ?_⟩
    · calc
        φ (Assembly.e x) * f = φ (Assembly.s x * x) * f := by rw [Assembly.s_mul]
        _ = (φ (Assembly.s x) * φ x) * f := by rw [map_mul]
        _ = φ (Assembly.s x) * (φ x * f) := mul_assoc _ _ _
        _ = φ (Assembly.s x) * φ x := by rw [hxf]
        _ = φ (Assembly.e x) := by rw [← map_mul, Assembly.s_mul]
    · calc
        f * φ (Assembly.e x) = f * φ (x * Assembly.s x) := by rw [Assembly.mul_s]
        _ = f * (φ x * φ (Assembly.s x)) := by rw [map_mul]
        _ = (f * φ x) * φ (Assembly.s x) := (mul_assoc _ _ _).symm
        _ = φ x * φ (Assembly.s x) := by rw [hfx]
        _ = φ (Assembly.e x) := by rw [← map_mul, Assembly.mul_s]

/-- Proposition `Prophom` (2): any semigroup homomorphism `φ : A →ₙ* B` between assemblies
preserves local inverses `s(x)`. -/
@[simp]
theorem map_s [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) (x : A) :
    φ (Assembly.s x) = Assembly.s (φ x) := by
  refine Assembly.s_unique ?_ ?_ ?_
  · rw [← map_mul, Assembly.mul_s, map_e]
  · rw [← map_mul, Assembly.s_mul, map_e]
  · rw [← map_e, Assembly.e_s, map_e]

/-- Example 4.2(1): every monoid homomorphism between groups is an assembly homomorphism
(i.e. preserves `*`, `e`, and `s`). -/
theorem monoidHom_map_e_and_s {G H : Type*} [Group G] [Group H]
    [IsAssembly G] [IsAssembly H] (φ : G →* H) (x : G) :
    φ (Assembly.e x) = Assembly.e (φ x) ∧ φ (Assembly.s x) = Assembly.s (φ x) :=
  ⟨map_e (φ : G →ₙ* H) x, map_s (φ : G →ₙ* H) x⟩

/-- Proposition 4.4: the set-theoretic image `Set.range φ` of a semigroup homomorphism `φ : A →ₙ* B`
between assemblies is a subassembly of `B`. -/
theorem isSubassembly_range [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    IsSubassembly (Set.range φ) := by
  obtain ⟨a₀⟩ := Assembly.nonempty A
  refine ⟨⟨φ a₀, a₀, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨x * Assembly.s y, by rw [map_mul, map_s]⟩

/-- The Clifford component `Assembly.cliffordComponent f` at an idempotent `f ∈ idempotents A`,
packaged as a `Group` on the subtype `{x : A // x ∈ Assembly.cliffordComponent f}`. -/
@[expose, instance_reducible]
noncomputable def cliffordComponentGroup [IsAssembly A] {f : A} (hf : f ∈ idempotents A) :
    Group (Assembly.cliffordComponent f) where
  mul x y := ⟨x.1 * y.1, by
    have hx : Assembly.e x.1 = f := x.2
    have hy : Assembly.e y.1 = f := y.2
    change Assembly.e (x.1 * y.1) = f
    rw [Assembly.e_mul_eq, hx, hy, hf]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one := ⟨f, Assembly.e_eq_self_of_idem hf⟩
  one_mul x := Subtype.ext (by
    have hx : Assembly.e x.1 = f := x.2
    calc
      f * x.1 = Assembly.e x.1 * x.1 := by rw [hx]
      _ = x.1 := Assembly.e_mul x.1)
  mul_one x := Subtype.ext (by
    have hx : Assembly.e x.1 = f := x.2
    calc
      x.1 * f = x.1 * Assembly.e x.1 := by rw [hx]
      _ = x.1 := Assembly.mul_e x.1)
  inv x := ⟨Assembly.s x.1, by
    have hx : Assembly.e x.1 = f := x.2
    change Assembly.e (Assembly.s x.1) = f
    rw [Assembly.e_s, hx]⟩
  inv_mul_cancel x := Subtype.ext (by
    have hx : Assembly.e x.1 = f := x.2
    exact (Assembly.s_mul x.1).trans hx)

/-- The `f`-th component group homomorphism `φ_f : A_f →* B_{φ f}` induced by `φ : A →ₙ* B` at an
idempotent `f ∈ idempotents A`. -/
@[expose]
noncomputable def componentHom [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B)
    {f : A} (hf : f ∈ idempotents A) :
    let _ := cliffordComponentGroup hf
    let _ := cliffordComponentGroup (A := B) (show φ f ∈ idempotents B by
      rw [mem_idempotents_iff, ← map_mul, hf])
    (Assembly.cliffordComponent f) →* (Assembly.cliffordComponent (φ f)) :=
  let _ := cliffordComponentGroup hf
  let _ := cliffordComponentGroup (A := B) (show φ f ∈ idempotents B by
    rw [mem_idempotents_iff, ← map_mul, hf])
  { toFun := fun x ↦ ⟨φ x.1, by
      have hx : Assembly.e x.1 = f := x.2
      change Assembly.e (φ x.1) = φ f
      rw [← map_e, hx]⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1) }

/-- Repaired Proposition 4.5 (injectivity): an assembly homomorphism `φ : A →ₙ* B` is injective
if and only if every component homomorphism `componentHom φ hf` is injective AND `φ` is injective
on `idempotents A`. (Counterexample without `Set.InjOn φ (idempotents A)`:
`InfSemigroup Bool →ₙ* Unit`; see `README.md#formalization-notes`.) -/
theorem injective_iff_componentHom_injective [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    Function.Injective φ ↔
      Set.InjOn φ (idempotents A) ∧
        ∀ (f : A) (hf : f ∈ idempotents A), Function.Injective (componentHom φ hf) := by
  constructor
  · intro hφ
    refine ⟨hφ.injOn, fun f hf x y hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))⟩
  · rintro ⟨hIdem, hComp⟩ x y hxy
    have he_eq : Assembly.e x = Assembly.e y := by
      refine hIdem (Assembly.e_mul_e x) (Assembly.e_mul_e y) ?_
      rw [map_e, map_e, hxy]
    let f := Assembly.e x
    have hf : f ∈ idempotents A := Assembly.e_mul_e x
    let x' : Assembly.cliffordComponent f := ⟨x, rfl⟩
    let y' : Assembly.cliffordComponent f := ⟨y, he_eq.symm⟩
    have hcomp : x' = y' := hComp f hf (Subtype.ext hxy)
    exact congrArg Subtype.val hcomp

/-- Repaired Proposition 4.5 (surjectivity, exact general characterization): `φ : A →ₙ* B` is
surjective if and only if for every idempotent `ε ∈ E(B)`, `B_ε` equals the union of the images
`φ '' A_f` over `f ∈ E(A)` with `φ f = ε`. -/
theorem surjective_iff_exists_component_surjective [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    Function.Surjective φ ↔
      ∀ (ε : B), ε ∈ idempotents B → ∀ y ∈ Assembly.cliffordComponent ε,
        ∃ (f : A), f ∈ idempotents A ∧ φ f = ε ∧
          ∃ x ∈ Assembly.cliffordComponent f, φ x = y := by
  constructor
  · intro hφ ε hε y hy
    obtain ⟨x, rfl⟩ := hφ y
    have hy' : Assembly.e (φ x) = ε := hy
    refine ⟨Assembly.e x, Assembly.e_mul_e x, ?_, x, rfl, rfl⟩
    rw [map_e, hy']
  · intro h y
    obtain ⟨f, _, _, x, _, hxy⟩ := h (Assembly.e y) (Assembly.e_mul_e y) y rfl
    exact ⟨x, hxy⟩

/-- Sufficient condition for surjectivity in Proposition 4.5: if `φ` surjects `idempotents A` onto
`idempotents B` and every component homomorphism `componentHom φ hf` is surjective, then `φ` is
surjective. -/
theorem surjective_of_surjOn_idempotents_of_componentHom_surjective
    [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B)
    (hIdem : idempotents B ⊆ φ '' idempotents A)
    (hComp : ∀ (f : A) (hf : f ∈ idempotents A), Function.Surjective (componentHom φ hf)) :
    Function.Surjective φ := by
  intro y
  obtain ⟨f, hf, hφf⟩ := hIdem (Assembly.e_mul_e y)
  have hy_comp : y ∈ Assembly.cliffordComponent (φ f) := by
    change Assembly.e y = φ f
    exact hφf.symm
  obtain ⟨⟨x, _⟩, hx⟩ := hComp f hf ⟨y, hy_comp⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- When `φ` is injective on `idempotents A`, surjectivity of `φ` is equivalent to surjectivity onto
`idempotents B` together with surjectivity of every component homomorphism `componentHom φ hf`. -/
theorem surjective_iff_componentHom_surjective_of_injOn_idempotents
    [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) (hInj : Set.InjOn φ (idempotents A)) :
    Function.Surjective φ ↔
      idempotents B ⊆ φ '' idempotents A ∧
        ∀ (f : A) (hf : f ∈ idempotents A), Function.Surjective (componentHom φ hf) := by
  constructor
  · intro hφ
    refine ⟨fun b hb ↦ ?_, fun f hf ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hφ b
      exact ⟨Assembly.e a, Assembly.e_mul_e a, by rw [map_e, Assembly.e_eq_self_of_idem hb]⟩
    · obtain ⟨x, hx⟩ := hφ y
      have he_eq : Assembly.e x = f := by
        refine hInj (Assembly.e_mul_e x) hf ?_
        rw [map_e, hx]
        exact hy
      exact ⟨⟨x, he_eq⟩, Subtype.ext hx⟩
  · rintro ⟨hIdem, hComp⟩
    exact surjective_of_surjOn_idempotents_of_componentHom_surjective φ hIdem hComp

/-- The **assembly kernel**
$\mathrm{Ker}(\varphi) = \{x \in A \mid \varphi(x) \in \varphi(E(A))\}
= \bigcup_{e \in E(A)} \{x \in A \mid \varphi(x) = \varphi(e)\}$. -/
@[expose] def homKernel (φ : A →ₙ* B) : Set A :=
  {x : A | ∃ f ∈ idempotents A, φ x = φ f}

lemma homKernel_def (φ : A →ₙ* B) :
    homKernel φ = {x : A | ∃ f ∈ idempotents A, φ x = φ f} := rfl

@[simp, grind =]
theorem mem_homKernel_iff (φ : A →ₙ* B) {x : A} :
    x ∈ homKernel φ ↔ ∃ f ∈ idempotents A, φ x = φ f :=
  Iff.rfl

/-- Every idempotent of `A` lies in `homKernel φ`. -/
theorem idempotents_subset_homKernel (φ : A →ₙ* B) :
    idempotents A ⊆ homKernel φ :=
  fun f hf ↦ ⟨f, hf, rfl⟩

/-- Formula before Corollary 4.6: `homKernel φ` equals `φ ⁻¹' (φ '' Set.range Assembly.e)`. -/
theorem homKernel_eq_preimage_range_e [IsAssembly A] (φ : A →ₙ* B) :
    homKernel φ = φ ⁻¹' (φ '' Set.range (Assembly.e (S := A))) := by
  ext x
  simp only [mem_homKernel_iff, Set.mem_preimage, Set.mem_image, Assembly.range_e_eq_idempotents]
  exact ⟨fun ⟨f, hf, hxf⟩ ↦ ⟨f, hf, hxf.symm⟩, fun ⟨f, hf, hxf⟩ ↦ ⟨f, hf, hxf.symm⟩⟩

/-- `homKernel φ` is a subassembly of `A`. -/
theorem isSubassembly_homKernel [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    IsSubassembly (homKernel φ) := by
  obtain ⟨a₀⟩ := Assembly.nonempty A
  refine ⟨⟨Assembly.e a₀, Assembly.e a₀, Assembly.e_mul_e a₀, rfl⟩, ?_⟩
  rintro x ⟨f, hf, hxf⟩ y ⟨g, hg, hyf⟩
  refine ⟨f * g, Assembly.mul_mem_idempotents hf hg, ?_⟩
  have hsg : Assembly.s g = g := by
    rw [← Assembly.e_eq_self_of_idem hg, Assembly.s_e]
  rw [map_mul, map_s, hxf, hyf, ← map_s, hsg, ← map_mul]

/-- Formula before Corollary 4.6: `homKernel φ` equals `{x : A | φ x = φ (Assembly.e x)}`
unconditionally for any assembly homomorphism `φ`. -/
theorem homKernel_eq [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    homKernel φ = {x : A | φ x = φ (Assembly.e x)} := by
  ext x
  constructor
  · rintro ⟨f, hf, hxf⟩
    have h1 : φ (Assembly.e x) = φ f := by
      rw [map_e, hxf, ← map_e, Assembly.e_eq_self_of_idem hf]
    exact hxf.trans h1.symm
  · intro hx
    exact ⟨Assembly.e x, Assembly.e_mul_e x, hx⟩

/-- Special case of `homKernel_eq` retaining the `Set.InjOn φ (idempotents A)` hypothesis
for backwards compatibility. -/
theorem homKernel_eq_of_injOn_idempotents [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B)
    (_hInj : Set.InjOn φ (idempotents A)) :
    homKernel φ = {x : A | φ x = φ (Assembly.e x)} :=
  homKernel_eq φ

/-- Repaired Corollary 4.6: an assembly homomorphism `φ : A →ₙ* B` is injective if and only if
`homKernel φ = idempotents A` AND `φ` is injective on `idempotents A`. (Counterexample without
`Set.InjOn φ (idempotents A)`: `InfSemigroup Bool →ₙ* Unit`; see
`README.md#formalization-notes`.) -/
theorem injective_iff_homKernel_eq_idempotents [IsAssembly A] [IsAssembly B] (φ : A →ₙ* B) :
    Function.Injective φ ↔ homKernel φ = idempotents A ∧ Set.InjOn φ (idempotents A) := by
  constructor
  · intro hφ
    refine ⟨?_, hφ.injOn⟩
    ext x
    constructor
    · rintro ⟨f, hf, hxf⟩
      exact hφ hxf ▸ hf
    · exact fun hx ↦ idempotents_subset_homKernel φ hx
  · rintro ⟨hKer, hInj⟩ x y hxy
    have hker_eq : homKernel φ = {z : A | φ z = φ (Assembly.e z)} :=
      homKernel_eq φ
    rw [hKer] at hker_eq
    have he_eq : Assembly.e x = Assembly.e y := by
      refine hInj (Assembly.e_mul_e x) (Assembly.e_mul_e y) ?_
      rw [map_e, map_e, hxy]
    have hxy_idem : x * Assembly.s y ∈ idempotents A := by
      rw [hker_eq]
      change φ (x * Assembly.s y) = φ (Assembly.e (x * Assembly.s y))
      rw [map_mul, map_s, ← hxy, ← map_s, ← map_mul, Assembly.mul_s, map_e,
        Assembly.e_mul_eq, Assembly.e_s, he_eq, Assembly.e_mul_e, ← map_e]
      exact congrArg φ he_eq
    have h1 : x * Assembly.s y = Assembly.e y := by
      rw [← he_eq, ← Assembly.e_eq_self_of_idem hxy_idem, Assembly.e_mul_eq,
        Assembly.e_s, he_eq, Assembly.e_mul_e]
    calc
      x = x * Assembly.e x := (Assembly.mul_e x).symm
      _ = x * (Assembly.s y * y) := by rw [Assembly.s_mul, he_eq]
      _ = (x * Assembly.s y) * y := (mul_assoc _ _ _).symm
      _ = Assembly.e y * y := by rw [h1]
      _ = y := Assembly.e_mul y

/-- Repaired Example 4.7: if an assembly `A` has an idempotent `m ∈ idempotents A` that is a top
element of `idempotents A` (`∀ e ∈ idempotents A, e * m = m ∧ m * e = m`) AND whose Clifford
component is trivial (`Assembly.cliffordComponent m = {m}`, so `m` is a two-sided zero of `A`),
then every homomorphism `φ : A →ₙ* G` into a group `G` is trivial (`φ a = 1` for all `a ∈ A`).
(Without triviality of `A_m`, `id : Multiplicative (ZMod 2) →ₙ* Multiplicative (ZMod 2)` is a
counterexample; see `README.md#formalization-notes`.) -/
theorem trivial_hom_to_group_of_top_trivial [IsAssembly A] {G : Type*} [Group G] (φ : A →ₙ* G)
    {m : A} (hm : m ∈ idempotents A)
    (hmax : ∀ e ∈ idempotents A, e * m = m ∧ m * e = m)
    (htriv : ∀ x ∈ Assembly.cliffordComponent m, x = m) (a : A) :
    φ a = 1 := by
  have hm_zero : ∀ x : A, x * m = m := by
    intro x
    have hx_comp : x * m ∈ Assembly.cliffordComponent m := by
      change Assembly.e (x * m) = m
      rw [Assembly.e_mul_eq, Assembly.e_eq_self_of_idem hm,
        (hmax (Assembly.e x) (Assembly.e_mul_e x)).1]
    exact htriv (x * m) hx_comp
  have hφm_idem : φ m * φ m = φ m := by rw [← map_mul, hm]
  have hφm : φ m = 1 := by
    simpa using congrArg (· * (φ m)⁻¹) hφm_idem
  calc
    φ a = φ a * 1 := (mul_one (φ a)).symm
    _ = φ a * φ m := by rw [hφm]
    _ = φ (a * m) := (map_mul φ a m).symm
    _ = φ m := by rw [hm_zero a]
    _ = 1 := hφm

end Homomorphisms

end Papers.arxiv_2309_11078
