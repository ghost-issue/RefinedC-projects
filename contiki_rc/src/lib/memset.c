/* Reference implementation of memset. It only serves to show that the
 * specification that memb.c relies on (include/memset_spec.h) is implementable. */
#include "memset_spec.h"

//@rc::import memset_extra from contiki.lib.src.lib.memset (for proofs only)

[[rc::tactics("all: solve_memset.")]]
void *memset(void *s, int c, size_t n)
{
  unsigned char *p = s;
  size_t i;

  [[rc::exists("i : nat")]]
  [[rc::inv_vars("i : i @ int<size_t>", "p : s @ &own<place<s>>")]]
  [[rc::inv_vars("s : s @ &own<array<u8, {replicate i (0 @ int u8) ++ replicate (ly_size ly - i)%nat (uninit u8)}>>")]]
  [[rc::constraints("{i ≤ ly_size ly}", "{s `has_layout_loc` ly}")]]
  for(i = 0; i < n; ++i) {
    p[i] = (unsigned char)c;
  }
  return s;
}
