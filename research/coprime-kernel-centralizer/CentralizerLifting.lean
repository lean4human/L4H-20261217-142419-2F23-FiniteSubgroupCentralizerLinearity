import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group

namespace KourovkaCentralizer

theorem map_centralizer_of_prime_not_dvd_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (surjective : Function.Surjective f) (H : Subgroup G)
    {p : ℕ} [Fact p.Prime] (pGroup : IsPGroup p H)
    (primeToKernel : ¬ p ∣ Nat.card f.ker) :
    (Subgroup.centralizer (H : Set G)).map f =
      Subgroup.centralizer (H.map f : Set Q) := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨h, hh, rfl⟩
    simpa only [map_mul] using congrArg f (Subgroup.mem_centralizer_iff.mp hg h hh)
  · intro hq
    let Fiber := {g : G // f g = q}
    have imageCommutes (h : H) : Commute (f h.val) q :=
      Subgroup.mem_centralizer_iff.mp hq _ (Subgroup.mem_map_of_mem f h.property)
    let : MulAction H Fiber := {
      smul h g := ⟨h.val * g.val * h.val⁻¹, by
        simp only [map_mul, map_inv, g.property]
        exact (imageCommutes h).mul_inv_cancel⟩
      one_smul g := Subtype.ext (by change (1 : G) * g.val * 1⁻¹ = g.val; simp)
      mul_smul h k g := Subtype.ext (by
        change (h.val * k.val) * g.val * (h.val * k.val)⁻¹ =
          h.val * (k.val * g.val * k.val⁻¹) * h.val⁻¹
        group) }
    obtain ⟨g, rfl⟩ := surjective q
    have cardFiber : Nat.card Fiber = Nat.card f.ker :=
      Nat.card_congr (f.fiberEquivKer g)
    obtain ⟨lift, fixed⟩ := pGroup.nonempty_fixed_point_of_prime_not_dvd_card Fiber
      (cardFiber.symm ▸ primeToKernel)
    refine ⟨lift.val, Subgroup.mem_centralizer_iff.mpr ?_, lift.property⟩
    intro h hh
    have eq := congrArg Subtype.val (MulAction.mem_fixedPoints.mp fixed ⟨h, hh⟩)
    change h * lift.val * h⁻¹ = lift.val at eq
    calc
      h * lift.val = (h * lift.val * h⁻¹) * h := by group
      _ = lift.val * h := by rw [eq]

theorem finite_centralizer_image_of_prime_not_dvd_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (surjective : Function.Surjective f) (H : Subgroup G)
    {p : ℕ} [Fact p.Prime] (pGroup : IsPGroup p H)
    (primeToKernel : ¬ p ∣ Nat.card f.ker)
    [Finite (Subgroup.centralizer (H : Set G))] :
    Finite (Subgroup.centralizer (H.map f : Set Q)) := by
  rw [← map_centralizer_of_prime_not_dvd_kernel f surjective H pGroup primeToKernel]
  exact Finite.of_surjective
    (fun g : Subgroup.centralizer (H : Set G) =>
      (⟨f g.val, Subgroup.mem_map_of_mem f g.property⟩ :
        (Subgroup.centralizer (H : Set G)).map f))
    (by
      rintro ⟨q, g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩)

end KourovkaCentralizer

#print axioms KourovkaCentralizer.map_centralizer_of_prime_not_dvd_kernel
#print axioms KourovkaCentralizer.finite_centralizer_image_of_prime_not_dvd_kernel
