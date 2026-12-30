/* Specification of the C library function memset, as far as memb.c uses it.
 * The specification is proved for the reference implementation in src/lib/memset.c. */
#ifndef VERIF_MEMSET_SPEC_H_
#define VERIF_MEMSET_SPEC_H_
#include <string.h>

//@rc::require contiki.lib.src.lib.memset
//@rc::import memset_def from contiki.lib.src.lib.memset

/* memset(s, 0, n): overwrites n bytes that the caller owns with zeros. */
[[rc::parameters("s : loc", "ly : layout")]]
[[rc::args("s @ &own<uninit<ly>>", "{0} @ int<i32>", "{ly_size ly} @ int<size_t>")]]
[[rc::returns("s @ &own<place<s>>")]]
[[rc::ensures("own s : zero_bytes<ly>")]]
void *memset(void *s, int c, size_t n);

#endif
