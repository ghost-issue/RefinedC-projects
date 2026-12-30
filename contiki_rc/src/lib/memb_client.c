/* A client of memb: shows that the specifications in memb.h are usable and say
 * what one expects. RefinedC proves that the assertions never fail. */
#include <assert.h>
#include "contiki.h"
#include "lib/memb.h"

//@rc::require contiki.lib.src.lib.memb
//@rc::import memb_extra from contiki.lib.src.lib.memb (for proofs only)

/* Allocating and freeing a block restores the pool, and freeing the block a
 * second time is detected. */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "used : {list bool}")]]
[[rc::args("m @ &own<{(ly, mem, used)} @ memb>")]]
[[rc::ensures("own m : {(ly, mem, used)} @ memb")]]
[[rc::tactics("all: solve_memb_client.")]]
void memb_client(struct memb *m)
{
  void *p = memb_alloc(m);

  if(p == NULL) {
    return;
  }
  assert(memb_free(m, p) == 0);
  assert(memb_free(m, p) == -1);
}
