/* Verification shim around the real header (src/lib/list.h).
 *
 * list_item_next() declares a function-local `struct list` that has the same tag
 * as the file-level `struct list` of list.c. RefinedC maps both to one Coq name
 * and rejects the clash, so the tag is alpha-renamed while the header is read.
 * This also renames the parameters called `list`, which has no semantic effect. */
#ifndef VERIF_LIST_SHIM_H_
#define VERIF_LIST_SHIM_H_
#define list list_hdr
#include "../../src/lib/list.h"
#undef list
#endif
