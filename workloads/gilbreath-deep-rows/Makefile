PREFIX ?= /usr/local

clean:
	@:

install:
	install -d "$(PREFIX)/bin"
	install -m 0555 deep-rows.sh deep_rows.py "$(PREFIX)/bin/"

.PHONY: clean install
