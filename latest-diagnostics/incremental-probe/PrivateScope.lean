namespace A
namespace C
private def x : Nat := 7
private theorem hx : x=7 := rfl
end C
end A
namespace B
open A.C
example : A.C.x=7 := rfl
example : x=7 := rfl
example : A.C.x=7 := A.C.hx
end B
