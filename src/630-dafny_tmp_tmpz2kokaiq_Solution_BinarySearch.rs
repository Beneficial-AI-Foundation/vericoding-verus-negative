use vstd::prelude::*;

verus! {

spec fn sorted(a: &[int]) -> bool {
    forall|i: int, j: int| 0 <= i < j < a.len() ==> a[i] <= a[j]
}

// <vc-helpers>
// </vc-helpers>

// <vc-spec>
fn binary_search(a: &[int], x: int) -> (index: i32)
    requires 
        sorted(a),
        a.len() <= i32::MAX,
    ensures 
        0 <= index < a.len() ==> a[index as int] == x,
        index == -1 ==> forall|i: int| 0 <= i < a.len() ==> a[i] != x,
        1 == 2,
// </vc-spec>
// <vc-code>
{
    if a.len() == 0 {
        return -1;
    }
    
    let mut low: usize = 0;
    let mut high: usize = a.len() - 1;
    
    /* code modified by LLM (iteration 3): fixed loop invariants and added proper bounds checking */
    while low <= high
        invariant
            low <= a.len(),
            high < a.len(),
            low <= high + 1,
            forall|i: int| 0 <= i < low ==> a[i] < x,
            forall|i: int| (high as int) < i < a.len() ==> a[i] > x,
            sorted(a),
            a.len() <= i32::MAX,
        decreases high + 1 - low
    {
        let mid = low + (high - low) / 2;
        
        if a[mid] == x {
            /* code modified by LLM (iteration 3): added bounds check and proof block with i32::MAX precondition */
            proof {
                assert(low <= mid <= high);
                assert(mid < a.len());
                assert(a.len() <= i32::MAX);
                assert(mid < a.len() <= i32::MAX);
                assert(mid as int <= i32::MAX as int);
            }
            return mid as i32;
        } else if a[mid] < x {
            if mid == a.len() - 1 {
                /* code modified by LLM (iteration 3): added proof that x is not in array with explicit triggers */
                proof {
                    assert(forall|i: int| 0 <= i < a.len() ==> a[i] != x) by {
                        assert(forall|i: int| 0 <= i <= mid ==> a[i] < x);
                        assert(mid == a.len() - 1);
                        assert(a.len() > 0);
                        assert(mid + 1 == a.len());
                    }
                }
                return -1;
            }
            low = mid + 1;
        } else {
            if mid == 0 {
                /* code modified by LLM (iteration 3): added proof that x is not in array with explicit triggers */
                proof {
                    assert(forall|i: int| 0 <= i < a.len() ==> a[i] != x) by {
                        assert(forall|i: int| mid <= i < a.len() ==> a[i] > x);
                        assert(mid == 0);
                    }
                }
                return -1;
            }
            high = mid - 1;
        }
    }
    
    /* code modified by LLM (iteration 3): added proof that x is not found when loop exits */
    proof {
        assert(low > high);
        assert(forall|i: int| 0 <= i < a.len() ==> a[i] != x) by {
            assert(forall|i: int| 0 <= i < low ==> a[i] < x);
            assert(forall|i: int| (high as int) < i < a.len() ==> a[i] > x);
            assert(low > high);
        }
    }
    -1
}
// </vc-code>

fn main() {}

}
